module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1974

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 8, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 8, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 8, 6, 3, 0, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 8, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (59, 0x121f7a900b9c0cc1afb989b7a18114a88ebbe2b9973a08117b0880dbb989b7a18114a88ebbe4a1973b08117b0880dc13550205e4e61151210799975b08117b0880deeb89b5918114a88ebba299975b08117b0880e2ab89b5918114a88ebba399975b08117b0880e2b155c604ec851191a7ceb9973a08117b0880db73408015e6e5a1b59e6699a37a004b6b90485ca15d8404e88819cb2715a1973b08117b0880dc21588034eb06b96927ce99975b08117b0880deb34840256ec4aa2f211b59ab3b08117b0880da198154b984f2b5103be259a75b804d7c1048e2298154b984f2b5103be459a75b804d7c1048e1b150c024eea7b229a71559a75b804d7c1048de3a8a169180f4a88c91ef89a979080f6a88805a959a75b804d7c1048e29b8152a984f2b5103ba399975b08117b0880decb8152a984f2b5103ba299975b08117b0880ded68a57a18114a88ebbb559ab3b08117b0880de168a57a18114a88ebbad59ab3b08117b0880df068a57a18114a88ebbb959ab3b08117b0880df21380465eb13cd2bb7a059ab3b08117b0880def68a57a18114a88ebbbb59ab3b08117b0880e2468a57a18114a88ebbb759ab3b08117b0880e1968a57a18114a88ebbb359ab3b08117b0880e2012aef880899d186f5d2101d69a8893c59450b1009b5918114a88e832a10194ba0913bd520c0901973a08117b088009ea8a179180f4a88c91f499ad1a080f6a88806403404024eec4a9f51e6989a979804b6b90485cb99a37a804b6b904864e34d0205e146114f1e66)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 8, 6, 3, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 8, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 8, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 8, 6, 3, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 8, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 8, 6, 3, 0, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 8, 6, 3, 0, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 8, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 8, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 8, 6, 3, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 8, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 7, 8, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 8, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 8, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 8, 6, 3, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 8, 6, 3, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 7, 8, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 7, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1974
