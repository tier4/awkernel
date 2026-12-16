ifeq ($(RELEASE), 1)
	OPT = --release
	BUILD = release
else
	BUILD = debug
	OPT = --features debug
endif

# Schedulers to build, e.g. SCHED="gedf prioritized_fifo". All of them if unset.
# See the `sched_*` features of awkernel_async_lib.
ifneq ($(strip $(SCHED)),)
	SCHED_OPT = --no-default-features $(addprefix --features sched_,$(SCHED) $(SYSTEM_SCHED))
endif

# Scheduler of the main task and the services, and their priorities (0 - 31),
# e.g. SYSTEM_SCHED=gedf. The defaults are prioritized_fifo, MAIN_PRIORITY=31,
# and SERVICE_PRIORITY=16. See SchedulerType::system_main().
ifneq ($(strip $(SYSTEM_SCHED)),)
export AWKERNEL_SYSTEM_SCHED = $(strip $(SYSTEM_SCHED))
endif
ifneq ($(strip $(MAIN_PRIORITY)),)
export AWKERNEL_MAIN_PRIORITY = $(strip $(MAIN_PRIORITY))
endif
ifneq ($(strip $(SERVICE_PRIORITY)),)
export AWKERNEL_SERVICE_PRIORITY = $(strip $(SERVICE_PRIORITY))
endif

ifeq ($(BSP),raspi3)
	RUSTC_MISC_ARGS = -C target-cpu=cortex-a53
	AARCH64_OPT = $(OPT) --features raspi
else ifeq ($(BSP),raspi4)
	RUSTC_MISC_ARGS = -C target-cpu=cortex-a72
	AARCH64_OPT = $(OPT) --features raspi
else ifeq ($(BSP),raspi5)
	RUSTC_MISC_ARGS = -C target-cpu=cortex-a76
	AARCH64_OPT = $(OPT) --features raspi5
else ifeq ($(BSP),aarch64_virt)
	RUSTC_MISC_ARGS = -C target-cpu=cortex-a72
	AARCH64_OPT = $(OPT) --features aarch64_virt
endif

RUSTC_MISC_ARGS += -C panic=unwind

ifndef $(LD)
	LD = rust-lld -flavor gnu
	# LD = ld.gold
endif


QEMUPORT=5556

# Link scripts
LINKERDIR=kernel/ld
X86_64_LD=$(LINKERDIR)/x86_64-link.lds
RV32_LD=$(LINKERDIR)/rv32-link.lds
RV64_LD=$(LINKERDIR)/rv64-link.lds

RUSTV=nightly-2026-11-09

all: aarch64 x86_64 riscv32 riscv64 std

check: check_aarch64 check_x86_64 check_std check_riscv32 check_riscv64

clippy:
	cargo +$(RUSTV) clippy_x86 $(SCHED_OPT)
	cargo +$(RUSTV) clippy_raspi $(SCHED_OPT)
	cargo +$(RUSTV) clippy_raspi5 $(SCHED_OPT)
	cargo +$(RUSTV) clippy_aarch64_virt $(SCHED_OPT)
	cargo +$(RUSTV) clippy_rv32 $(SCHED_OPT)
	cargo +$(RUSTV) clippy_rv64 $(SCHED_OPT)
	cargo +$(RUSTV) clippy_std $(SCHED_OPT)
	cargo +$(RUSTV) clippy_rd_gen_to_dags

udeps:
	cargo +$(RUSTV) udeps_x86

cargo: target/aarch64-kernel/$(BUILD)/awkernel kernel-x86_64.elf std

FORCE:

# AArch64
aarch64: kernel8.img

# The kernel does not compile without a board, so check every board if BSP is
# unset. raspi3 is not listed, because it has the same features as raspi4.
check_aarch64: FORCE
ifeq ($(BSP),)
	$(MAKE) check_aarch64 BSP=aarch64_virt
	$(MAKE) check_aarch64 BSP=raspi4
	$(MAKE) check_aarch64 BSP=raspi5
else
	cargo +$(RUSTV) check_aarch64 $(AARCH64_OPT) $(SCHED_OPT)
endif

target/aarch64-kernel/$(BUILD)/awkernel: FORCE
	RUSTFLAGS="$(RUSTC_MISC_ARGS)" cargo +$(RUSTV) aarch64 $(AARCH64_OPT) $(SCHED_OPT)
	python3 scripts/embed_debug_info.py $@

kernel8.img: target/aarch64-kernel/$(BUILD)/awkernel
	rust-objcopy -O binary target/aarch64-kernel/$(BUILD)/awkernel $@

QEMU_AARCH64_ARGS= -kernel kernel8.img
QEMU_AARCH64_ARGS+= -serial stdio
QEMU_AARCH64_ARGS+= -monitor telnet::$(QEMUPORT),server,nowait # -d int

## Raspi3

QEMU_RASPI3_ARGS= -m 1024 -M raspi3b -dtb misc/raspi3/bcm2710-rpi-3-b-plus.dtb $(QEMU_AARCH64_ARGS)

qemu-raspi3:
	qemu-system-aarch64 $(QEMU_RASPI3_ARGS)

debug-raspi3:
	qemu-system-aarch64 $(QEMU_RASPI3_ARGS) -s -S

gdb-raspi3:
	gdb-multiarch -x scripts/aarch64-debug.gdb

## Virt

QEMU_AARCH64_VIRT_ARGS= -M virt,gic-version=3 -cpu cortex-a72 $(QEMU_AARCH64_ARGS)
QEMU_AARCH64_VIRT_ARGS+= -m 1G -smp cpus=4
QEMU_AARCH64_VIRT_ARGS+= -netdev user,id=net0,hostfwd=udp::4445-:2000
QEMU_AARCH64_VIRT_ARGS+= -device e1000e,netdev=net0,mac=12:34:56:11:22:33
QEMU_AARCH64_VIRT_ARGS+= -object filter-dump,id=net0,netdev=net0,file=packets_net0.pcap
QEMU_AARCH64_VIRT_ARGS+= -netdev user,id=net1,hostfwd=udp::4446-:2001
QEMU_AARCH64_VIRT_ARGS+= -device virtio-net-pci,netdev=net1,mac=12:34:56:11:22:34
QEMU_AARCH64_VIRT_ARGS+= -object filter-dump,id=net1,netdev=net1,file=packets_net1.pcap
QEMU_AARCH64_VIRT_ARGS+= -nographic

qemu-aarch64-virt:
	qemu-system-aarch64 $(QEMU_AARCH64_VIRT_ARGS)

debug-aarch64-virt:
	qemu-system-aarch64 $(QEMU_AARCH64_VIRT_ARGS) -s -S

gdb-aarch64-virt:
	gdb-multiarch -x scripts/aarch64-debug.gdb

# x86_64

x86_64: x86_64_uefi.img

check_x86_64:
	cargo +$(RUSTV) check_x86 $(SCHED_OPT)

kernel-x86_64.elf: FORCE
	RUSTFLAGS="$(RUSTC_MISC_ARGS)" cargo +$(RUSTV) x86 $(OPT) $(SCHED_OPT)
	python3 scripts/embed_debug_info.py $@

x86_64_boot.img: kernel-x86_64.elf
	RUSTFLAGS="$(RUSTC_MISC_ARGS)" cargo +$(RUSTV) run --release --package x86bootdisk --no-default-features --features bios -- --kernel $< --output $@ --boot-type bios

x86_64_uefi.img: kernel-x86_64.elf
	RUSTFLAGS="$(RUSTC_MISC_ARGS)" cargo +$(RUSTV) run --release --package x86bootdisk --no-default-features --features uefi -- --kernel $< --output $@ --pxe x86_64_uefi_pxe_boot --boot-type uefi

OVMF_PATH := $(shell cat ${HOME}/.ovmfpath)

QEMU_X86_ARGS= -drive if=pflash,format=raw,readonly=on,file=${OVMF_PATH}/code.fd
QEMU_X86_ARGS+= -drive if=pflash,format=raw,file=${OVMF_PATH}/vars_qemu.fd
QEMU_X86_ARGS+= -drive format=raw,file=x86_64_uefi.img
QEMU_X86_ARGS+= -machine q35
QEMU_X86_ARGS+= -device qemu-xhci,id=xhci
QEMU_X86_ARGS+= -device usb-kbd,bus=xhci.0
QEMU_X86_ARGS+= -serial stdio -smp 4 -monitor telnet::5556,server,nowait
QEMU_X86_ARGS+= -m 4G -smp cpus=16
QEMU_X86_ARGS+= -object memory-backend-ram,size=1G,id=m0
QEMU_X86_ARGS+= -object memory-backend-ram,size=1G,id=m1
QEMU_X86_ARGS+= -object memory-backend-ram,size=1G,id=m2
QEMU_X86_ARGS+= -object memory-backend-ram,size=1G,id=m3
QEMU_X86_ARGS+= -numa node,memdev=m0,cpus=0-3,nodeid=0
QEMU_X86_ARGS+= -numa node,memdev=m1,cpus=4-7,nodeid=1
QEMU_X86_ARGS+= -numa node,memdev=m2,cpus=8-11,nodeid=2
QEMU_X86_ARGS+= -numa node,memdev=m3,cpus=12-15,nodeid=3
# QEMU_X86_ARGS+= -d int # debug interrupt
# QEMU_X86_ARGS+= --trace apic_mem_writel # debug APIC
# QEMU_X86_ARGS+= --trace "e1000e_irq_*" --trace "pci_cfg_*" # debug e1000e and PCI

QEMU_X86_NET_ARGS=$(QEMU_X86_ARGS)
QEMU_X86_NET_ARGS+= -netdev user,id=net0,hostfwd=udp::4445-:2000
QEMU_X86_NET_ARGS+= -device e1000e,netdev=net0,mac=12:34:56:11:22:33
QEMU_X86_NET_ARGS+= -object filter-dump,id=net0,netdev=net0,file=packets_net0.pcap
QEMU_X86_NET_ARGS+= -netdev user,id=net1,hostfwd=udp::4446-:2001
QEMU_X86_NET_ARGS+= -device virtio-net-pci,netdev=net1,mac=12:34:56:11:22:34,disable-legacy=on,disable-modern=off,speed=1000,duplex=full
QEMU_X86_NET_ARGS+= -object filter-dump,id=net1,netdev=net1,file=packets_net1.pcap

tcp-dump:
	tcpdump -vvv -XXnr packets.pcap

server:
	python3 scripts/udp.py

qemu-x86_64-net:
	cp ${OVMF_PATH}/vars.fd ${OVMF_PATH}/vars_qemu.fd
	cat /dev/null > packets.pcap
	qemu-system-x86_64  $(QEMU_X86_NET_ARGS)

qemu-x86_64:
	cp ${OVMF_PATH}/vars.fd ${OVMF_PATH}/vars_qemu.fd
	qemu-system-x86_64 $(QEMU_X86_ARGS)

debug-x86_64:
	cp ${OVMF_PATH}/vars.fd ${OVMF_PATH}/vars_qemu.fd
	qemu-system-x86_64 $(QEMU_X86_ARGS) -s -S

qemu-x86_64-nographic:
	cp ${OVMF_PATH}/vars.fd ${OVMF_PATH}/vars_qemu.fd
	qemu-system-x86_64 $(QEMU_X86_ARGS) -nographic

gdb-x86_64:
	cp ${OVMF_PATH}/vars.fd ${OVMF_PATH}/vars_qemu.fd
	gdb-multiarch -x scripts/x86-debug.gdb

# riscv32

riscv32:
	cargo +$(RUSTV) rv32 $(OPT) $(SCHED_OPT)

check_riscv32: FORCE
	cargo +$(RUSTV) check_rv32 $(SCHED_OPT)

# riscv64

riscv64:
ifeq ($(RELEASE), 1)
	cargo +$(RUSTV) rv64 --release $(SCHED_OPT)
else
	cargo +$(RUSTV) rv64 --release $(SCHED_OPT)
endif

check_riscv64: FORCE
	cargo +$(RUSTV) check_rv64 $(SCHED_OPT)

qemu-riscv64: target/riscv64gc-unknown-none-elf/release/awkernel
	qemu-system-riscv64 -machine virt -bios none -kernel $< -m 1G -nographic -smp 4 -monitor telnet::5556,server,nowait

qemu-riscv32: target/riscv32imac-unknown-none-elf/$(BUILD)/awkernel
	qemu-system-riscv32 -machine virt -bios none -kernel $< -m 1G -nographic -smp 4 -monitor telnet::5556,server,nowait


# Linux / macOS

std: FORCE
	cargo +$(RUSTV) std $(OPT) $(SCHED_OPT)

check_std: FORCE
	cargo +$(RUSTV) check_std $(SCHED_OPT)

run-std:
	cargo +$(RUSTV) run --package awkernel_userland --features std $(OPT) $(SCHED_OPT)

# Docs
docs: FORCE
	mdbook build -d $(CURDIR)/docs ./mdbook

# Test

test: FORCE
	cargo test_awkernel_lib
	cargo test_awkernel_async_lib -- --nocapture
	cargo test_awkernel_drivers
	cargo test_smoltcp
	cargo test_rd_gen_to_dags

# Format

fmt: FORCE
	cargo +$(RUSTV) fmt

# Clean

clean: FORCE
	rm -rf *.o *.elf *.img x86_64_uefi_pxe_boot
	cargo clean


## QEMU Monitor

monitor : FORCE
	telnet localhost $(QEMUPORT)
