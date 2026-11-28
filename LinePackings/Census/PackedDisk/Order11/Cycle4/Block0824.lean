module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0824

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32960 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 1, 0, 2, 0, 4, 5, 2, 1] 6 47 w = true :=
  ⟨unpackHints 4 16 72 [
      (73, 0x1152408d163a90e9f12213200cb73280e2801152408d163a90cf5928807d62662460971928807d62662460cf4928807d62662460d02928807d62662460cf501152408d163a90d8c928807d62662460d0c928807d62662460d8c928807d62662460da1928807d6266246095701152408d163a90f33928807d62662460d0b12213200cb73280d2601152408d163a90eaa12213200cb73280e2a01152408d163a90d0201152408d163a90da101152408d163a90f7a9b0807d2265a4616e29b0807d2265a4616e39b0807d2265a4616e19b0807d6265a4616df9b0807d6265a4616de9b0807d6265a4616dda452374d87510017bda308054a26724617ac9452375187510017ada28807ca2662460d27a452374d87510017fca28807ca2662460d6a928807d6266246095b928807d6266246095aa452374d87510017bba308054a26724617a2a308054a26724617a3a308054a26724617a19452375187510017a59452375187510017a6a308054a26724617a49452375187510017a49452375187510017a7a28807ca2662460d24a28807ca2662460d25a28807ca2662460d23928807d62662460d11928807d62662460d10928807d62662460d0fa28807ca2662460d97928807d62662460d8f928807d62662460d8e928807d62662460da59b0807d2265a4625e29b0807d2265a4625e39b0807d2265a4625e19b0807d6265a4625df9b0807d6265a4625de9b0807d6265a4625dda452374d8751003589a308054a26724634f09452375187510034f1200487199255232b3d4080471a0a955a2f33a452374d8751003581a308054a26724634e7a308054a26724634e8742ad9204b300825979452375187510034e99452375187510034ea742ad9204b300825984080433a0a955a25987526d8204b3008254e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32961 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 1, 0, 2, 0, 4, 5, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32962 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 4, 5, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32963 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 4, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32964 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32965 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32966 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32967 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32968 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32969 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32970 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32971 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32972 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32973 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32974 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32975 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32976 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32977 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32978 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32979 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32980 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 6 54 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32981 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 4, 5, 2, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32982 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32983 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 2, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32984 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32985 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 1, 2, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32986 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 1, 2, 0, 4, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32987 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32988 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32989 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 1, 0, 1, 2, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32990 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 1, 0, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32991 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 1, 0, 1, 2, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32992 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 2, 0, 4, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32993 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 2, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32994 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 1, 0, 1, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32995 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 2, 0, 4, 5, 2, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32996 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 4, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32997 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32998 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32999 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0824
