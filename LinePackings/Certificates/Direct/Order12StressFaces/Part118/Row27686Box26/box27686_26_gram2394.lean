module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2393_left.bind (run row27686Orientation.signs 2 0x87a182a1))).map Grid.toRows)
private def box27686_26_gram2394_run0 : Option (Grid 12) := box27686_26_gram2394_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2394_run0_eq : (box27686_26_gram2393_left.bind (run row27686Orientation.signs 2 0x87a182a1)) = box27686_26_gram2394_run0 := by decide +kernel

private theorem box27686_26_gram2394_run : box27686_26_gram2393_left.bind (run row27686Orientation.signs 2 0x87a182a1) = box27686_26_gram2394_run0 :=
  box27686_26_gram2394_run0_eq

private def box27686_26_gram2394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2394_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2394_left : Option (Grid 12) := box27686_26_gram2394_leftRows.map Grid.ofRows
private theorem box27686_26_gram2394_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2394_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2394_left := by decide +kernel

private def box27686_26_gram2394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2394_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2394_right : Option (Grid 12) := box27686_26_gram2394_rightRows.map Grid.ofRows
private theorem box27686_26_gram2394_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2394_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2394_right := by decide +kernel

private def box27686_26_gram2395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2394_left.bind (run row27686Orientation.signs 12 0x76536372765363727653637253719731327075a1a4717031))).map Grid.toRows)
private def box27686_26_gram2395_run0 : Option (Grid 12) := box27686_26_gram2395_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2395_run0_eq : (box27686_26_gram2394_left.bind (run row27686Orientation.signs 12 0x76536372765363727653637253719731327075a1a4717031)) = box27686_26_gram2395_run0 := by decide +kernel

private theorem box27686_26_gram2395_run : box27686_26_gram2394_left.bind (run row27686Orientation.signs 12 0x76536372765363727653637253719731327075a1a4717031) = box27686_26_gram2395_run0 :=
  box27686_26_gram2395_run0_eq

private def box27686_26_gram2395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2395_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2395_left : Option (Grid 12) := box27686_26_gram2395_leftRows.map Grid.ofRows
private theorem box27686_26_gram2395_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2395_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2395_left := by decide +kernel

private def box27686_26_gram2395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2395_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2395_right : Option (Grid 12) := box27686_26_gram2395_rightRows.map Grid.ofRows
private theorem box27686_26_gram2395_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2395_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2395_right := by decide +kernel

private def box27686_26_gram2396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2395_left.bind (run row27686Orientation.signs 32 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a587a19671a6218621762186b998b661a581939671a62186217621984086b984a761a587a19671a6217621617581937621984084a761a5807387a1a62161a581937653a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_26_gram2396_run0 : Option (Grid 12) := box27686_26_gram2396_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2396_run0_eq : (box27686_26_gram2395_left.bind (run row27686Orientation.signs 32 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a587a19671a6218621762186b998b661a581939671a62186217621984086b984a761a587a19671a6217621617581937621984084a761a5807387a1a62161a581937653a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a371537170313270)) = box27686_26_gram2396_run0 := by decide +kernel

private def box27686_26_gram2396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2396_run0.bind (run row27686Orientation.signs 32 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a587a19671a6218621762186b998b661a581939671a62186217621984086b984a761a587a19671a6217621617581937621))).map Grid.toRows)
private def box27686_26_gram2396_run32 : Option (Grid 12) := box27686_26_gram2396_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2396_run32_eq : (box27686_26_gram2396_run0.bind (run row27686Orientation.signs 32 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a587a19671a6218621762186b998b661a581939671a62186217621984086b984a761a587a19671a6217621617581937621)) = box27686_26_gram2396_run32 := by decide +kernel

private def box27686_26_gram2396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2396_run32.bind (run row27686Orientation.signs 32 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261))).map Grid.toRows)
private def box27686_26_gram2396_run64 : Option (Grid 12) := box27686_26_gram2396_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2396_run64_eq : (box27686_26_gram2396_run32.bind (run row27686Orientation.signs 32 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261)) = box27686_26_gram2396_run64 := by decide +kernel

private def box27686_26_gram2396_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2396_run64.bind (run row27686Orientation.signs 9 0x86b996b898b681938621984086b996b884a7))).map Grid.toRows)
private def box27686_26_gram2396_run96 : Option (Grid 12) := box27686_26_gram2396_run96Rows.map Grid.ofRows
private theorem box27686_26_gram2396_run96_eq : (box27686_26_gram2396_run64.bind (run row27686Orientation.signs 9 0x86b996b898b681938621984086b996b884a7)) = box27686_26_gram2396_run96 := by decide +kernel

private theorem box27686_26_gram2396_run : box27686_26_gram2395_left.bind (run row27686Orientation.signs 105 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a587a19671a6218621762186b998b661a581939671a62186217621984086b984a761a587a19671a6217621617581937621984084a761a5807387a1a62161a581937653a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a371537170313270) = box27686_26_gram2396_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a587a19671a6218621762186b998b661a581939671a62186217621984086b984a761a587a19671a6217621617581937621984084a761a5807387a1a62161a581937653a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a371537170313270 box27686_26_gram2396_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a587a19671a6218621762186b998b661a581939671a62186217621984086b984a761a587a19671a6217621617581937621 box27686_26_gram2396_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261 box27686_26_gram2396_run64_eq (box27686_26_gram2396_run96_eq)))

private def box27686_26_gram2396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2396_run96 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram2396_left : Option (Grid 12) := box27686_26_gram2396_leftRows.map Grid.ofRows
private theorem box27686_26_gram2396_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2396_run96 0 0 1 10 (146524557457807) false = box27686_26_gram2396_left := by decide +kernel

private def box27686_26_gram2396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2396_run96 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram2396_right : Option (Grid 12) := box27686_26_gram2396_rightRows.map Grid.ofRows
private theorem box27686_26_gram2396_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2396_run96 0 0 1 10 (146524557457807) true = box27686_26_gram2396_right := by decide +kernel

private def box27686_26_gram2397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2396_left.bind (run row27686Orientation.signs 5 0x32a7a283a382a3718261))).map Grid.toRows)
private def box27686_26_gram2397_run0 : Option (Grid 12) := box27686_26_gram2397_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2397_run0_eq : (box27686_26_gram2396_left.bind (run row27686Orientation.signs 5 0x32a7a283a382a3718261)) = box27686_26_gram2397_run0 := by decide +kernel

private theorem box27686_26_gram2397_run : box27686_26_gram2396_left.bind (run row27686Orientation.signs 5 0x32a7a283a382a3718261) = box27686_26_gram2397_run0 :=
  box27686_26_gram2397_run0_eq

def box27686_26_gram2397 : Tree 12 := .close 5 0x32a7a283a382a3718261
private theorem box27686_26_gram2397_checked : box27686_26_gram2397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2396_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2397_run (by decide +kernel)

private def box27686_26_gram2398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2396_right.bind (run row27686Orientation.signs 7 0x9761762196b898b661a5a6218621))).map Grid.toRows)
private def box27686_26_gram2398_run0 : Option (Grid 12) := box27686_26_gram2398_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2398_run0_eq : (box27686_26_gram2396_right.bind (run row27686Orientation.signs 7 0x9761762196b898b661a5a6218621)) = box27686_26_gram2398_run0 := by decide +kernel

private theorem box27686_26_gram2398_run : box27686_26_gram2396_right.bind (run row27686Orientation.signs 7 0x9761762196b898b661a5a6218621) = box27686_26_gram2398_run0 :=
  box27686_26_gram2398_run0_eq

def box27686_26_gram2398 : Tree 12 := .close 7 0x9761762196b898b661a5a6218621
private theorem box27686_26_gram2398_checked : box27686_26_gram2398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2396_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2398_run (by decide +kernel)

def box27686_26_gram2396 : Tree 12 := .split 105 0x86b996b898b681938621984086b996b884a798b661a581938073873296718261a6218621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a581938073873296718261a62186217621984086b984a798b661a587a19671a6218621762186b998b661a581939671a62186217621984086b984a761a587a19671a6217621617581937621984084a761a5807387a1a62161a581937653a6219840974061a5a273827321738073a6539143904363524031327084a743a787a352736372a371537170313270 1 10 (146524557457807) box27686_26_gram2397 box27686_26_gram2398
private theorem box27686_26_gram2396_checked : box27686_26_gram2396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2395_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2396_run box27686_26_gram2396_left_eq box27686_26_gram2396_right_eq box27686_26_gram2397_checked box27686_26_gram2398_checked

private def box27686_26_gram2399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2395_right.bind (run row27686Orientation.signs 32 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a671967186217621984086b984a798b661a5807387a1a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a6217621617581937621984084a761a5807387a1a62161a58193a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a35273a371537170313270))).map Grid.toRows)
private def box27686_26_gram2399_run0 : Option (Grid 12) := box27686_26_gram2399_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2399_run0_eq : (box27686_26_gram2395_right.bind (run row27686Orientation.signs 32 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a671967186217621984086b984a798b661a5807387a1a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a6217621617581937621984084a761a5807387a1a62161a58193a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a35273a371537170313270)) = box27686_26_gram2399_run0 := by decide +kernel

private def box27686_26_gram2399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2399_run0.bind (run row27686Orientation.signs 32 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a671967186217621984086b984a798b661a5807387a1a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a621762161758193))).map Grid.toRows)
private def box27686_26_gram2399_run32 : Option (Grid 12) := box27686_26_gram2399_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2399_run32_eq : (box27686_26_gram2399_run0.bind (run row27686Orientation.signs 32 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a671967186217621984086b984a798b661a5807387a1a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a621762161758193)) = box27686_26_gram2399_run32 := by decide +kernel

private def box27686_26_gram2399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2399_run32.bind (run row27686Orientation.signs 32 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a6719671))).map Grid.toRows)
private def box27686_26_gram2399_run64 : Option (Grid 12) := box27686_26_gram2399_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2399_run64_eq : (box27686_26_gram2399_run32.bind (run row27686Orientation.signs 32 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a6719671)) = box27686_26_gram2399_run64 := by decide +kernel

private def box27686_26_gram2399_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2399_run64.bind (run row27686Orientation.signs 3 0x86b984a798b6))).map Grid.toRows)
private def box27686_26_gram2399_run96 : Option (Grid 12) := box27686_26_gram2399_run96Rows.map Grid.ofRows
private theorem box27686_26_gram2399_run96_eq : (box27686_26_gram2399_run64.bind (run row27686Orientation.signs 3 0x86b984a798b6)) = box27686_26_gram2399_run96 := by decide +kernel

private theorem box27686_26_gram2399_run : box27686_26_gram2395_right.bind (run row27686Orientation.signs 99 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a671967186217621984086b984a798b661a5807387a1a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a6217621617581937621984084a761a5807387a1a62161a58193a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a35273a371537170313270) = box27686_26_gram2399_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a671967186217621984086b984a798b661a5807387a1a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a6217621617581937621984084a761a5807387a1a62161a58193a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a35273a371537170313270 box27686_26_gram2399_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a671967186217621984086b984a798b661a5807387a1a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a621762161758193 box27686_26_gram2399_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a6719671 box27686_26_gram2399_run64_eq (box27686_26_gram2399_run96_eq)))

private def box27686_26_gram2399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2399_run96 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram2399_left : Option (Grid 12) := box27686_26_gram2399_leftRows.map Grid.ofRows
private theorem box27686_26_gram2399_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2399_run96 0 0 1 10 (146524557457807) false = box27686_26_gram2399_left := by decide +kernel

private def box27686_26_gram2399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2399_run96 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram2399_right : Option (Grid 12) := box27686_26_gram2399_rightRows.map Grid.ofRows
private theorem box27686_26_gram2399_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2399_run96 0 0 1 10 (146524557457807) true = box27686_26_gram2399_right := by decide +kernel

private def box27686_26_gram2400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2399_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a581938273984391439671a62186217621984086b984a743a798b661a587a384938193a2738732a6719671a471a3718261862176219840))).map Grid.toRows)
private def box27686_26_gram2400_run0 : Option (Grid 12) := box27686_26_gram2400_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2400_run0_eq : (box27686_26_gram2399_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a581938273984391439671a62186217621984086b984a743a798b661a587a384938193a2738732a6719671a471a3718261862176219840)) = box27686_26_gram2400_run0 := by decide +kernel

private theorem box27686_26_gram2400_run : box27686_26_gram2399_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a581938273984391439671a62186217621984086b984a743a798b661a587a384938193a2738732a6719671a471a3718261862176219840) = box27686_26_gram2400_run0 :=
  box27686_26_gram2400_run0_eq

def box27686_26_gram2400 : Tree 12 := .close 32 0x826186b996b898b661a581938273984391439671a62186217621984086b984a743a798b661a587a384938193a2738732a6719671a471a3718261862176219840
private theorem box27686_26_gram2400_checked : box27686_26_gram2400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2399_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2400_run (by decide +kernel)

private def box27686_26_gram2401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2399_right.bind (run row27686Orientation.signs 32 0x409884a798b6967187618621762186b996b898b661a581938273a67196714031862176219840213086b984a743a732a798b661a587a3807387a1a6719671a471a371))).map Grid.toRows)
private def box27686_26_gram2401_run0 : Option (Grid 12) := box27686_26_gram2401_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2401_run0_eq : (box27686_26_gram2399_right.bind (run row27686Orientation.signs 32 0x409884a798b6967187618621762186b996b898b661a581938273a67196714031862176219840213086b984a743a732a798b661a587a3807387a1a6719671a471a371)) = box27686_26_gram2401_run0 := by decide +kernel

private def box27686_26_gram2401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2401_run0.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_26_gram2401_run32 : Option (Grid 12) := box27686_26_gram2401_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2401_run32_eq : (box27686_26_gram2401_run0.bind (run row27686Orientation.signs 1 0x4098)) = box27686_26_gram2401_run32 := by decide +kernel

private theorem box27686_26_gram2401_run : box27686_26_gram2399_right.bind (run row27686Orientation.signs 33 0x409884a798b6967187618621762186b996b898b661a581938273a67196714031862176219840213086b984a743a732a798b661a587a3807387a1a6719671a471a371) = box27686_26_gram2401_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x409884a798b6967187618621762186b996b898b661a581938273a67196714031862176219840213086b984a743a732a798b661a587a3807387a1a6719671a471a371 box27686_26_gram2401_run0_eq (box27686_26_gram2401_run32_eq)

def box27686_26_gram2401 : Tree 12 := .close 33 0x409884a798b6967187618621762186b996b898b661a581938273a67196714031862176219840213086b984a743a732a798b661a587a3807387a1a6719671a471a371
private theorem box27686_26_gram2401_checked : box27686_26_gram2401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2399_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2401_run (by decide +kernel)

def box27686_26_gram2399 : Tree 12 := .split 99 0x86b984a798b661a580738732a671967182618621762186b998b661a58193a671967186217621984086b984a798b661a587a1a67196718621762186b998b661a58193a671967186217621984086b984a798b661a5807387a1a67196718621762186b998b661a58193a671967186217621984086b984a761a5807387a19671a6217621617581937621984084a761a5807387a1a62161a58193a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a35273a371537170313270 1 10 (146524557457807) box27686_26_gram2400 box27686_26_gram2401
private theorem box27686_26_gram2399_checked : box27686_26_gram2399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2395_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2399_run box27686_26_gram2399_left_eq box27686_26_gram2399_right_eq box27686_26_gram2400_checked box27686_26_gram2401_checked

def box27686_26_gram2395 : Tree 12 := .split 12 0x76536372765363727653637253719731327075a1a4717031 3 7 (73170009526101) box27686_26_gram2396 box27686_26_gram2399
private theorem box27686_26_gram2395_checked : box27686_26_gram2395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2394_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2395_run box27686_26_gram2395_left_eq box27686_26_gram2395_right_eq box27686_26_gram2396_checked box27686_26_gram2399_checked

private def box27686_26_gram2402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2394_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031))).map Grid.toRows)
private def box27686_26_gram2402_run0 : Option (Grid 12) := box27686_26_gram2402_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2402_run0_eq : (box27686_26_gram2394_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031)) = box27686_26_gram2402_run0 := by decide +kernel

private theorem box27686_26_gram2402_run : box27686_26_gram2394_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031) = box27686_26_gram2402_run0 :=
  box27686_26_gram2402_run0_eq

private def box27686_26_gram2402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2402_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2402_left : Option (Grid 12) := box27686_26_gram2402_leftRows.map Grid.ofRows
private theorem box27686_26_gram2402_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2402_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2402_left := by decide +kernel

private def box27686_26_gram2402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2402_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2402_right : Option (Grid 12) := box27686_26_gram2402_rightRows.map Grid.ofRows
private theorem box27686_26_gram2402_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2402_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2402_right := by decide +kernel

private def box27686_26_gram2403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2402_left.bind (run row27686Orientation.signs 32 0x76216175762161758273217332a021a7a273762132a0a94061a5a273a653765391436352a051973150314031327043a732a787a35273217391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2403_run0 : Option (Grid 12) := box27686_26_gram2403_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2403_run0_eq : (box27686_26_gram2402_left.bind (run row27686Orientation.signs 32 0x76216175762161758273217332a021a7a273762132a0a94061a5a273a653765391436352a051973150314031327043a732a787a35273217391436372a072a3715371437170313270)) = box27686_26_gram2403_run0 := by decide +kernel

private def box27686_26_gram2403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2403_run0.bind (run row27686Orientation.signs 4 0x7621617576216175))).map Grid.toRows)
private def box27686_26_gram2403_run32 : Option (Grid 12) := box27686_26_gram2403_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2403_run32_eq : (box27686_26_gram2403_run0.bind (run row27686Orientation.signs 4 0x7621617576216175)) = box27686_26_gram2403_run32 := by decide +kernel

private theorem box27686_26_gram2403_run : box27686_26_gram2402_left.bind (run row27686Orientation.signs 36 0x76216175762161758273217332a021a7a273762132a0a94061a5a273a653765391436352a051973150314031327043a732a787a35273217391436372a072a3715371437170313270) = box27686_26_gram2403_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x76216175762161758273217332a021a7a273762132a0a94061a5a273a653765391436352a051973150314031327043a732a787a35273217391436372a072a3715371437170313270 box27686_26_gram2403_run0_eq (box27686_26_gram2403_run32_eq)

private def box27686_26_gram2403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2403_run32 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram2403_left : Option (Grid 12) := box27686_26_gram2403_leftRows.map Grid.ofRows
private theorem box27686_26_gram2403_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2403_run32 0 0 1 10 (146524557457807) false = box27686_26_gram2403_left := by decide +kernel

private def box27686_26_gram2403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2403_run32 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram2403_right : Option (Grid 12) := box27686_26_gram2403_rightRows.map Grid.ofRows
private theorem box27686_26_gram2403_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2403_run32 0 0 1 10 (146524557457807) true = box27686_26_gram2403_right := by decide +kernel

private def box27686_26_gram2404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2403_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b961a582738173217380739143904382a196714031a62132a0984084a743a721a7617587a380a3a273807387a175a1a471a371))).map Grid.toRows)
private def box27686_26_gram2404_run0 : Option (Grid 12) := box27686_26_gram2404_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2404_run0_eq : (box27686_26_gram2403_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b961a582738173217380739143904382a196714031a62132a0984084a743a721a7617587a380a3a273807387a175a1a471a371)) = box27686_26_gram2404_run0 := by decide +kernel

private def box27686_26_gram2404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2404_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_26_gram2404_run32 : Option (Grid 12) := box27686_26_gram2404_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2404_run32_eq : (box27686_26_gram2404_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_26_gram2404_run32 := by decide +kernel

private theorem box27686_26_gram2404_run : box27686_26_gram2403_left.bind (run row27686Orientation.signs 34 0x86b996b898b69671973186217621984086b961a582738173217380739143904382a196714031a62132a0984084a743a721a7617587a380a3a273807387a175a1a471a371) = box27686_26_gram2404_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b69671973186217621984086b961a582738173217380739143904382a196714031a62132a0984084a743a721a7617587a380a3a273807387a175a1a471a371 box27686_26_gram2404_run0_eq (box27686_26_gram2404_run32_eq)

def box27686_26_gram2404 : Tree 12 := .close 34 0x86b996b898b69671973186217621984086b961a582738173217380739143904382a196714031a62132a0984084a743a721a7617587a380a3a273807387a175a1a471a371
private theorem box27686_26_gram2404_checked : box27686_26_gram2404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2403_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2404_run (by decide +kernel)

private def box27686_26_gram2405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2403_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b996b821a798b661a587a3a273827381a2a3729671a0519731a6218621762132a098409740213086b984a721a798b661a587a390a3a273827380739143a372a671967140318621762132a0a94098409740213084a743a732a721a7617587a390a3a273807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2405_run0 : Option (Grid 12) := box27686_26_gram2405_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2405_run0_eq : (box27686_26_gram2403_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b996b821a798b661a587a3a273827381a2a3729671a0519731a6218621762132a098409740213086b984a721a798b661a587a390a3a273827380739143a372a671967140318621762132a0a94098409740213084a743a732a721a7617587a390a3a273807387a175a182a1a471a371)) = box27686_26_gram2405_run0 := by decide +kernel

private def box27686_26_gram2405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2405_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b996b821a798b661a587a3a273827381a2a3729671a0519731a6218621762132a098409740213086b984a721a798b6))).map Grid.toRows)
private def box27686_26_gram2405_run32 : Option (Grid 12) := box27686_26_gram2405_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2405_run32_eq : (box27686_26_gram2405_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b996b821a798b661a587a3a273827381a2a3729671a0519731a6218621762132a098409740213086b984a721a798b6)) = box27686_26_gram2405_run32 := by decide +kernel

private theorem box27686_26_gram2405_run : box27686_26_gram2403_right.bind (run row27686Orientation.signs 64 0xa283a2738273a382a372826132a0213086b996b821a798b661a587a3a273827381a2a3729671a0519731a6218621762132a098409740213086b984a721a798b661a587a390a3a273827380739143a372a671967140318621762132a0a94098409740213084a743a732a721a7617587a390a3a273807387a175a182a1a471a371) = box27686_26_gram2405_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xa283a2738273a382a372826132a0213086b996b821a798b661a587a3a273827381a2a3729671a0519731a6218621762132a098409740213086b984a721a798b661a587a390a3a273827380739143a372a671967140318621762132a0a94098409740213084a743a732a721a7617587a390a3a273807387a175a182a1a471a371 box27686_26_gram2405_run0_eq (box27686_26_gram2405_run32_eq)

def box27686_26_gram2405 : Tree 12 := .close 64 0xa283a2738273a382a372826132a0213086b996b821a798b661a587a3a273827381a2a3729671a0519731a6218621762132a098409740213086b984a721a798b661a587a390a3a273827380739143a372a671967140318621762132a0a94098409740213084a743a732a721a7617587a390a3a273807387a175a182a1a471a371
private theorem box27686_26_gram2405_checked : box27686_26_gram2405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2403_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2405_run (by decide +kernel)

def box27686_26_gram2403 : Tree 12 := .split 36 0x76216175762161758273217332a021a7a273762132a0a94061a5a273a653765391436352a051973150314031327043a732a787a35273217391436372a072a3715371437170313270 1 10 (146524557457807) box27686_26_gram2404 box27686_26_gram2405
private theorem box27686_26_gram2403_checked : box27686_26_gram2403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2402_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2403_run box27686_26_gram2403_left_eq box27686_26_gram2403_right_eq box27686_26_gram2404_checked box27686_26_gram2405_checked

private def box27686_26_gram2406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2402_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a58273a621213021a761a5a62132a02130a273973132a0974021a761a5a273a6539143904363525031403132a043a732a787a3a2735273a0736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2406_run0 : Option (Grid 12) := box27686_26_gram2406_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2406_run0_eq : (box27686_26_gram2402_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a58273a621213021a761a5a62132a02130a273973132a0974021a761a5a273a6539143904363525031403132a043a732a787a3a2735273a0736372a072a3715371437170313270)) = box27686_26_gram2406_run0 := by decide +kernel

private def box27686_26_gram2406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2406_run0.bind (run row27686Orientation.signs 10 0x61a5a671762161a5a671762161a58273a6212130))).map Grid.toRows)
private def box27686_26_gram2406_run32 : Option (Grid 12) := box27686_26_gram2406_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2406_run32_eq : (box27686_26_gram2406_run0.bind (run row27686Orientation.signs 10 0x61a5a671762161a5a671762161a58273a6212130)) = box27686_26_gram2406_run32 := by decide +kernel

private theorem box27686_26_gram2406_run : box27686_26_gram2402_right.bind (run row27686Orientation.signs 42 0x61a5a671762161a5a671762161a58273a621213021a761a5a62132a02130a273973132a0974021a761a5a273a6539143904363525031403132a043a732a787a3a2735273a0736372a072a3715371437170313270) = box27686_26_gram2406_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a671762161a5a671762161a58273a621213021a761a5a62132a02130a273973132a0974021a761a5a273a6539143904363525031403132a043a732a787a3a2735273a0736372a072a3715371437170313270 box27686_26_gram2406_run0_eq (box27686_26_gram2406_run32_eq)

private def box27686_26_gram2406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2406_run32 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram2406_left : Option (Grid 12) := box27686_26_gram2406_leftRows.map Grid.ofRows
private theorem box27686_26_gram2406_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2406_run32 0 0 1 10 (146524557457807) false = box27686_26_gram2406_left := by decide +kernel

private def box27686_26_gram2406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2406_run32 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram2406_right : Option (Grid 12) := box27686_26_gram2406_rightRows.map Grid.ofRows
private theorem box27686_26_gram2406_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2406_run32 0 0 1 10 (146524557457807) true = box27686_26_gram2406_right := by decide +kernel

private def box27686_26_gram2407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2406_left.bind (run row27686Orientation.signs 32 0x819798b697a387a3a983a38287329671826197318621762198a032a0a940213086b996b898b661a581938673a273827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a371a0517621))).map Grid.toRows)
private def box27686_26_gram2407_run0 : Option (Grid 12) := box27686_26_gram2407_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2407_run0_eq : (box27686_26_gram2406_left.bind (run row27686Orientation.signs 32 0x819798b697a387a3a983a38287329671826197318621762198a032a0a940213086b996b898b661a581938673a273827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a371a0517621)) = box27686_26_gram2407_run0 := by decide +kernel

private def box27686_26_gram2407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2407_run0.bind (run row27686Orientation.signs 17 0x819798b697a387a3a983a38287329671826197318621762198a032a0a940213086b9))).map Grid.toRows)
private def box27686_26_gram2407_run32 : Option (Grid 12) := box27686_26_gram2407_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2407_run32_eq : (box27686_26_gram2407_run0.bind (run row27686Orientation.signs 17 0x819798b697a387a3a983a38287329671826197318621762198a032a0a940213086b9)) = box27686_26_gram2407_run32 := by decide +kernel

private theorem box27686_26_gram2407_run : box27686_26_gram2406_left.bind (run row27686Orientation.signs 49 0x819798b697a387a3a983a38287329671826197318621762198a032a0a940213086b996b898b661a581938673a273827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a371a0517621) = box27686_26_gram2407_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x819798b697a387a3a983a38287329671826197318621762198a032a0a940213086b996b898b661a581938673a273827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a371a0517621 box27686_26_gram2407_run0_eq (box27686_26_gram2407_run32_eq)

def box27686_26_gram2407 : Tree 12 := .close 49 0x819798b697a387a3a983a38287329671826197318621762198a032a0a940213086b996b898b661a581938673a273827380739143904382a1a671967163714031762132a0984084a743a721a761a587a380a3a273807387a1a671a471a371a0517621
private theorem box27686_26_gram2407_checked : box27686_26_gram2407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2406_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2407_run (by decide +kernel)

private def box27686_26_gram2408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2406_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a38673a073a3728732703296718261321086b921a798b661a5637587a3a273a372a671967186217621632132a098402130321084a732a721a761a5a273807370a287a175a1a671a471a371a051))).map Grid.toRows)
private def box27686_26_gram2408_run0 : Option (Grid 12) := box27686_26_gram2408_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2408_run0_eq : (box27686_26_gram2406_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a38673a073a3728732703296718261321086b921a798b661a5637587a3a273a372a671967186217621632132a098402130321084a732a721a761a5a273807370a287a175a1a671a471a371a051)) = box27686_26_gram2408_run0 := by decide +kernel

private def box27686_26_gram2408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2408_run0.bind (run row27686Orientation.signs 11 0x409884a798b687a380a38673a073a372873270329671))).map Grid.toRows)
private def box27686_26_gram2408_run32 : Option (Grid 12) := box27686_26_gram2408_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2408_run32_eq : (box27686_26_gram2408_run0.bind (run row27686Orientation.signs 11 0x409884a798b687a380a38673a073a372873270329671)) = box27686_26_gram2408_run32 := by decide +kernel

private theorem box27686_26_gram2408_run : box27686_26_gram2406_right.bind (run row27686Orientation.signs 43 0x409884a798b687a380a38673a073a3728732703296718261321086b921a798b661a5637587a3a273a372a671967186217621632132a098402130321084a732a721a761a5a273807370a287a175a1a671a471a371a051) = box27686_26_gram2408_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409884a798b687a380a38673a073a3728732703296718261321086b921a798b661a5637587a3a273a372a671967186217621632132a098402130321084a732a721a761a5a273807370a287a175a1a671a471a371a051 box27686_26_gram2408_run0_eq (box27686_26_gram2408_run32_eq)

def box27686_26_gram2408 : Tree 12 := .close 43 0x409884a798b687a380a38673a073a3728732703296718261321086b921a798b661a5637587a3a273a372a671967186217621632132a098402130321084a732a721a761a5a273807370a287a175a1a671a471a371a051
private theorem box27686_26_gram2408_checked : box27686_26_gram2408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2406_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2408_run (by decide +kernel)

def box27686_26_gram2406 : Tree 12 := .split 42 0x61a5a671762161a5a671762161a58273a621213021a761a5a62132a02130a273973132a0974021a761a5a273a6539143904363525031403132a043a732a787a3a2735273a0736372a072a3715371437170313270 1 10 (146524557457807) box27686_26_gram2407 box27686_26_gram2408
private theorem box27686_26_gram2406_checked : box27686_26_gram2406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2402_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2406_run box27686_26_gram2406_left_eq box27686_26_gram2406_right_eq box27686_26_gram2407_checked box27686_26_gram2408_checked

def box27686_26_gram2402 : Tree 12 := .split 4 0x507375a1a4717031 3 7 (73170009526101) box27686_26_gram2403 box27686_26_gram2406
private theorem box27686_26_gram2402_checked : box27686_26_gram2402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2394_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2402_run box27686_26_gram2402_left_eq box27686_26_gram2402_right_eq box27686_26_gram2403_checked box27686_26_gram2406_checked

def box27686_26_gram2394 : Tree 12 := .split 2 0x87a182a1 1 7 (-61474421511911) box27686_26_gram2395 box27686_26_gram2402
theorem box27686_26_gram2394_checked : box27686_26_gram2394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2393_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2394_run box27686_26_gram2394_left_eq box27686_26_gram2394_right_eq box27686_26_gram2395_checked box27686_26_gram2402_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
