inline min(a,b,ret) {
	d_step {
		if
		:: a < b -> ret = a
		:: else -> ret = b
		fi
	}
}
