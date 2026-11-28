module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0873

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34920 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] 5 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (47, 0x100d59208e62a210a910095820ca63a75a7f100d592888732258f0510119518233925d3b0566233971495b1b1591011a298233923db101011929823392041104a861220a7b4a1b1510093a38c853230fa40566233971495b1b14980958184c521e2e8f000938184c521e02fb04a861220a7b4a1b76740cb65240120a5607700958184c52244db8740cb65240120a560871a0a20054921b4bf41220c30094929f0eea656602393138d77812510119518233925d01700958184c52244dc0656602393138d77814700958184c5224457951013a31c2341275c471a0a20054921b4bf771a0a20054921b4bf571a0a20054921b52ae0090c200d283960165008d25110c742b0f1d10095820ca63a759bc100d5928887322590e510119518233925d12700958184c52244dbea4e202312f38d760a7a4e202312f38d760a80204f54a00334b0395000937184c522002e310095820ca63a7599d100d59288873225953a4e202392c38d7698a100d58208e62a40f1e756602412c38d77a93100d4428907326607f12a8e30088932365a51224c30090a29f1553000937184c522002e5000937184c522003bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34921 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34922 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackHints 4 16 72 [
      (58, 0x3518b83a60224722773398b85260224722753498b75220224721985090c200d283aa1a968090a200d473240aa184aa40090e5b4f30a630053a3090429f2f9c6009381854521e2e860289373282444f14fb91a0d50814711257a3a4e202312f38d760b330053a3090429f2f95600937185452202ccba4e202312f38d760af600937185452202cd271a0a20054921b410a71a0a20054921b4bfb028916524243cf0e4350090408d463a73a3830051a308e42a528426009381854521e2e80a4e202312f38d760a901853a31c4441610a9018519518443960ac801853a31c444161ad630051a308e42a52843300537309042a92fab600937185452202cd7656602393138d7781371a0a20054921b4bf6600937185452203a3930051a308e42a52846600937185452202cd3a4e202312f38d760a601853a31c4441610a501853a31c444161ad530051a308e42a528491180b941c8232b1b8330051a308e42a5284a30051a308e42a52847600937185452202cd68ce8b1a5c761006929300537309042a92fac600937185452202cd9756602412c38d77a941180b941c8232b1de091a0d40814711453f4600937185452203a3b8008e408d253290b108008e408d253290b0f8008e408d253290b138090a200d473240a548090a200d473240a5a6009381854521e2e87600937185452202cde600937185452203a3c600937185452202cda600937185452202cdd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34923 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] 6 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x8d26d3bd43490122bd8d26d3bd43490122bc8d26d3bd43490122bb8d26d3bd43490122ba100d37209462a00a6a1100f9215033281599)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34924 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 0, 3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34925 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 5, 3, 0, 0, 3, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (11, 0x7204d8526032cb093a7204d8526032cb08f87204d8526032cb09135100f84a8233120ce05100f84a8233120cdc5100f84a8233120cb68204f54aa0334b19ac7204d8526032cb08f60114e408d2a3230b990114e408d2a3230b4a0114e408d2a3230bbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34926 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 5, 3, 0, 0, 3, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34927 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 3, 0, 0, 3, 5, 5, 2, 1] 7 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (24, 0x7204d942a032cb09455100f84a8233120ce51224f61014819617891224f510158198134f1224f510158198139d0114f9205461a1150c0114f9205461a114fb0114f9205461a1150d0114f9205461a115b71224f51015819815431224f510158198159b1224f510158198155a0114f9205461a115d21224f510158198150f0114f9205461a116880114f9205461a116600114f9205461a116890114f9205461a116610114f9205461a115d31224f51014819815531224f51014819815c30114f9205461a116770114f9205461a116780114f9205461a11598)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34928 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 3, 5, 5, 2, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34929 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 5, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34930 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34931 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34932 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34933 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34934 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34935 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34936 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34937 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34938 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 4, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34939 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34940 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34941 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34942 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34943 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34944 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34945 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (9, 0x7891251015819813471b2498d1c401960c0aa3a634c58601151ef7009105101371980019151c0332454c540c0aa3a0754980120b1f200091051013719800642015261855821c0b732014e408d593230b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34946 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34947 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34948 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34949 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34950 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 4, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34951 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 0, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34952 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 0, 4, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34953 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34954 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34955 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34956 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34957 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 4, 5, 5, 2, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34958 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34959 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0873
