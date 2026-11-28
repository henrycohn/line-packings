module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2295

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91800 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x310027314895e9194863204074244552ed2091008cc5111674e15861b308046390a95e1512680008a408d4645d38090110067214c95e1505a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91801 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91802 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackHints 5 15 76 [
      (74, 0xa45239d9877a8800e06a45239d9877a8800e07bc5239d1877a8800e03a45239d9877a8800e08a45239d9877a8800e09bc5239d1877a8800e04a45239d9877a8800e0abc5239d1877a8800e05b30809522672d230d85b30809522672d230d86b30809522672d230d84a308095e2672d230d7fa308095e2672d230d7ea45239d9877a8800dbca45239d9877a8800dbdbc5239d1877a8800db8a45239d9877a8800dbea45239d9877a8800dbfbc5239d1877a8800db9a45239d9877a8800dc0bc5239d1877a8800dbab2880951e6645230627b2880951e6645230628b2880951e6645230626a288095de66452305eda288095de66452305eca288095de66452306368dde7ac9434b0809f968dde7ac9434b0809f998dde7ac9434b0809f8a8dde7ac9434b0809f978dde7ac9434b0809f9a8dde7ac9434b0809f8b8dde7ac9434b0809f988dde7ac9434b0809f8992880b5202435e79f6292880b5202435e79f6392880b5202435e79f6192880a5a02435e79f3a92880a5a02435e79f392004871992552d192769de277d1434b080aad89de277d1434b080aad99de277d1434b080aada1008a619d2442d512748dde7ac9434b0809f8d8dde7ac9434b0809f8e8dde7ac9434b0809f911008a619d2442d5125a8dde7ac9434b0809f8f8dde7ac9434b0809f928dde7ac9434b0809f858dde7ac9434b0809f90200483329253ef193f02004871992552d1949c2004871992552d19277200ce4095664e914601b28807328244a27be9801196a284e34112c9c9a288065a42441e797883008c5091674e15c5e3a288065a42441e797891008a619d2442d512751008a619d2442d51265a288065a42441e797a4a288065a42441e797a5a288065a42441e797a3a288065a42441e79773a288065a42441e7977240804619ca856d31202200ce4095664e914600510023328893ef1990e920403428453eed19151008a619d2442d51256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91803 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 126 w = true :=
  ⟨unpackHints 5 15 76 [
      (16, 0x1152408d4645d6873e12216200d472d9206c212216200d472d92073aa288095de66452305be01152408d4645d68727a288095de66452305d201152408d4645d6874212216200d472d9206c112216200d472d92073901152408d4645d6874c01154408d6645d38b1201152119957a637862e92880b55e66452305b492880b55e664523062e92880b55e664523063001152119957a6378630)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91804 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91805 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 8 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (2, 0xbc880855e662d23059d95880855e662d23059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91806 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91807 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91808 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91809 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91810 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91811 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91812 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91813 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91814 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91815 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91816 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91817 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91818 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91819 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91820 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91821 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91822 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91823 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91824 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91825 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91826 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91827 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91828 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91829 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91830 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91831 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91832 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91833 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91834 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91835 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91836 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91837 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91838 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91839 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2295
