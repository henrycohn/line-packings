module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0097

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x8d125188549f0a87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 0, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 1, 0, 0, 2, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 2, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 2, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (10, 0xa4a237258b30091f948d2637258b30091fa38d2637258b30091fa4a4a237258b30091f95a4a237258b30091f96a46637258b30091f9fa46637258b30091fa0a46637258b30091fa1a46637258b30091fa20105051988951d1331)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 2, 0, 1, 1, 0] 5 30 w = true :=
  ⟨unpackHints 4 16 72 [
      (29, 0x184e6209454a00b22a4e237258b30091f9b8d6637258b30091fa6008d32398855230fc5100d543a04549a1a827540c2184a44a0167ea4c0c2184a441c120aa4c0c2184a441c0a0a7540c2184a44a01667acc0c2184a441c12597540c2184a44a016650380c2184a44a000e704c0c2184a441c00c47540c2184a44a0166d00980999d1495700537540c2184a44a01668acc0c2184a441c125a7540c2184a44a016667540c2184a44a0166e01202999d55a5812b77540c2184a44a013ba010503214e652412080000c2184a441c91217540c2184a44a015c7a380c2184a44a01561a4c0c2184a441c0f8b01202aa24b69df10120380c2184a44a000f5011c2aa21369d50933)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 2, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 1, 0, 0, 2, 0, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 2, 0, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 1, 0, 0, 2, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 0, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0097
