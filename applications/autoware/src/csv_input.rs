//! Sensor CSVs embedded at build time (see `build.rs`) and replayed by the source nodes.

use alloc::{vec, vec::Vec};
use core::sync::atomic::{AtomicUsize, Ordering};
use csv_core::{ReadRecordResult, Reader};
use imu_driver::ImuCsvRow;
use vehicle_velocity_converter::VelocityCsvRow;

include!(concat!(env!("OUT_DIR"), "/csv_data.rs"));

/// Rows of one CSV, handed out in order and from the start again after the last one.
pub struct CsvReplay<T> {
    name: &'static str,
    rows: Vec<T>,
    next: AtomicUsize,
}

impl<T: Clone> CsvReplay<T> {
    fn new(name: &'static str, rows: Vec<T>) -> Self {
        Self {
            name,
            rows,
            next: AtomicUsize::new(0),
        }
    }

    /// The next row, or `None` when the CSV is empty.
    pub fn next_row(&self) -> Option<T> {
        let len = self.rows.len();
        if len == 0 {
            return None;
        }
        let index = self.next.fetch_add(1, Ordering::Relaxed) % len;
        if index == len - 1 {
            log::info!("{}: end of CSV, replaying from the first row", self.name);
        }
        self.rows.get(index).cloned()
    }
}

/// The embedded IMU CSV (`IMU_CSV_PATH`). Empty if it was not given or failed to parse.
pub fn imu_replay() -> CsvReplay<ImuCsvRow> {
    let rows = parse_csv(IMU_CSV_DATA_STR, imu_row).unwrap_or_else(|e| {
        log::warn!("IMU CSV: {e}; using synthetic IMU data");
        Vec::new()
    });
    log::info!("IMU CSV: {} rows", rows.len());
    CsvReplay::new("imu_driver", rows)
}

/// The embedded velocity CSV (`VELOCITY_CSV_PATH`). Empty if it was not given or failed to
/// parse.
pub fn velocity_replay() -> CsvReplay<VelocityCsvRow> {
    let rows = parse_csv(VELOCITY_CSV_DATA_STR, velocity_row).unwrap_or_else(|e| {
        log::warn!("velocity CSV: {e}; using synthetic velocity data");
        Vec::new()
    });
    log::info!("velocity CSV: {} rows", rows.len());
    CsvReplay::new("vehicle_velocity_converter", rows)
}

/// One `imu_raw.csv` record: `timestamp_sec, timestamp_nanosec, orientation_{x,y,z,w},
/// angular_velocity_{x,y,z}, linear_acceleration_{x,y,z}`.
fn imu_row(fields: &[&str]) -> Result<ImuCsvRow, &'static str> {
    let [sec, nsec, _, _, _, _, wx, wy, wz, ax, ay, az, ..] = fields else {
        return Err("IMU CSV has insufficient columns");
    };
    Ok(ImuCsvRow {
        timestamp: parse_timestamp(sec, nsec)?,
        angular_velocity: common_types::Vector3::new(
            parse_f64(wx)?,
            parse_f64(wy)?,
            parse_f64(wz)?,
        ),
        linear_acceleration: common_types::Vector3::new(
            parse_f64(ax)?,
            parse_f64(ay)?,
            parse_f64(az)?,
        ),
    })
}

/// One `velocity_status.csv` record: `timestamp_sec, timestamp_nanosec,
/// longitudinal_velocity, lateral_velocity, heading_rate`.
fn velocity_row(fields: &[&str]) -> Result<VelocityCsvRow, &'static str> {
    let [sec, nsec, longitudinal, lateral, heading_rate, ..] = fields else {
        return Err("velocity CSV has insufficient columns");
    };
    Ok(VelocityCsvRow {
        timestamp: parse_timestamp(sec, nsec)?,
        longitudinal_velocity: parse_f64(longitudinal)?,
        lateral_velocity: parse_f64(lateral)?,
        heading_rate: parse_f64(heading_rate)?,
    })
}

/// Parses every record after the header line with `parse_row`.
fn parse_csv<T>(
    csv: &str,
    parse_row: fn(&[&str]) -> Result<T, &'static str>,
) -> Result<Vec<T>, &'static str> {
    let mut rows = Vec::new();
    let mut reader = Reader::new();
    let mut input = csv.as_bytes();
    let mut output = vec![0u8; 4096];
    let mut ends = vec![0usize; 32];
    let mut header_skipped = false;

    loop {
        let (result, in_read, _out_written, num_fields) =
            reader.read_record(input, &mut output, &mut ends);
        input = input.get(in_read..).unwrap_or_default();

        if matches!(result, ReadRecordResult::OutputFull) {
            return Err("CSV record is longer than the read buffer");
        }
        // Without this check the rest of the record would be read as a new, misaligned record.
        if matches!(result, ReadRecordResult::OutputEndsFull) {
            return Err("CSV record has too many fields");
        }

        if num_fields == 0 {
            if matches!(result, ReadRecordResult::InputEmpty | ReadRecordResult::End) {
                break;
            }
            continue;
        }

        let mut fields: Vec<&str> = Vec::with_capacity(num_fields);
        let mut start = 0usize;
        for &end in ends.iter().take(num_fields) {
            let bytes = output
                .get(start..end)
                .ok_or("CSV field offsets are invalid")?;
            fields.push(core::str::from_utf8(bytes).map_err(|_| "CSV is not UTF-8")?);
            start = end;
        }

        if header_skipped {
            rows.push(parse_row(&fields)?);
        } else {
            header_skipped = true;
        }

        if matches!(result, ReadRecordResult::End) {
            break;
        }
    }

    Ok(rows)
}

fn parse_timestamp(sec: &str, nsec: &str) -> Result<u64, &'static str> {
    let sec = parse_u64(sec)?;
    let nsec = parse_u64(nsec)?;
    sec.checked_mul(1_000_000_000)
        .and_then(|ns| ns.checked_add(nsec))
        .ok_or("CSV timestamp overflows u64 nanoseconds")
}

fn parse_u64(field: &str) -> Result<u64, &'static str> {
    let trimmed = field.trim();
    if trimmed.is_empty() {
        return Ok(0);
    }
    trimmed.parse::<u64>().map_err(|_| "CSV field is not a u64")
}

fn parse_f64(field: &str) -> Result<f64, &'static str> {
    let trimmed = field.trim();
    if trimmed.is_empty() {
        return Ok(0.0);
    }
    trimmed
        .parse::<f64>()
        .map_err(|_| "CSV field is not an f64")
}
