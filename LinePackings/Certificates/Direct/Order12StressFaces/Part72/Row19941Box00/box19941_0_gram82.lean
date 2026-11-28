module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

/-! # Gram checks for row 19941 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_0_gram82_run : box19941_0_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram2_right

private def box19941_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram2_right 0 0 1 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram82_left : Option (Grid 12) := box19941_0_gram82_leftRows.map Grid.ofRows
private theorem box19941_0_gram82_left_eq : splitChild? row19941Orientation.signs box19941_0_gram2_right 0 0 1 11 (61200558828427) false = box19941_0_gram82_left := by decide +kernel

private def box19941_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram2_right 0 0 1 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram82_right : Option (Grid 12) := box19941_0_gram82_rightRows.map Grid.ofRows
private theorem box19941_0_gram82_right_eq : splitChild? row19941Orientation.signs box19941_0_gram2_right 0 0 1 11 (61200558828427) true = box19941_0_gram82_right := by decide +kernel

private def box19941_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram82_left.bind (run row19941Orientation.signs 2 0x54b1b251))).map Grid.toRows)
private def box19941_0_gram83_run0 : Option (Grid 12) := box19941_0_gram83_run0Rows.map Grid.ofRows
private theorem box19941_0_gram83_run0_eq : (box19941_0_gram82_left.bind (run row19941Orientation.signs 2 0x54b1b251)) = box19941_0_gram83_run0 := by decide +kernel

private theorem box19941_0_gram83_run : box19941_0_gram82_left.bind (run row19941Orientation.signs 2 0x54b1b251) = box19941_0_gram83_run0 :=
  box19941_0_gram83_run0_eq

private def box19941_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram83_run0 0 0 3 11 (-156381920337463) false).map Grid.toRows)
private def box19941_0_gram83_left : Option (Grid 12) := box19941_0_gram83_leftRows.map Grid.ofRows
private theorem box19941_0_gram83_left_eq : splitChild? row19941Orientation.signs box19941_0_gram83_run0 0 0 3 11 (-156381920337463) false = box19941_0_gram83_left := by decide +kernel

private def box19941_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram83_run0 0 0 3 11 (-156381920337463) true).map Grid.toRows)
private def box19941_0_gram83_right : Option (Grid 12) := box19941_0_gram83_rightRows.map Grid.ofRows
private theorem box19941_0_gram83_right_eq : splitChild? row19941Orientation.signs box19941_0_gram83_run0 0 0 3 11 (-156381920337463) true = box19941_0_gram83_right := by decide +kernel

private def box19941_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram83_left.bind (run row19941Orientation.signs 22 0x536265717541542121306120321074ba71baa1b421535362b43260326375437242717251754174ba4253b731))).map Grid.toRows)
private def box19941_0_gram84_run0 : Option (Grid 12) := box19941_0_gram84_run0Rows.map Grid.ofRows
private theorem box19941_0_gram84_run0_eq : (box19941_0_gram83_left.bind (run row19941Orientation.signs 22 0x536265717541542121306120321074ba71baa1b421535362b43260326375437242717251754174ba4253b731)) = box19941_0_gram84_run0 := by decide +kernel

private theorem box19941_0_gram84_run : box19941_0_gram83_left.bind (run row19941Orientation.signs 22 0x536265717541542121306120321074ba71baa1b421535362b43260326375437242717251754174ba4253b731) = box19941_0_gram84_run0 :=
  box19941_0_gram84_run0_eq

def box19941_0_gram84 : Tree 12 := .close 22 0x536265717541542121306120321074ba71baa1b421535362b43260326375437242717251754174ba4253b731
private theorem box19941_0_gram84_checked : box19941_0_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram83_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram84_run (by decide +kernel)

private theorem box19941_0_gram85_run : box19941_0_gram83_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram83_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram83_right

private def box19941_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram83_right 0 0 4 11 (156381920337462) false).map Grid.toRows)
private def box19941_0_gram85_left : Option (Grid 12) := box19941_0_gram85_leftRows.map Grid.ofRows
private theorem box19941_0_gram85_left_eq : splitChild? row19941Orientation.signs box19941_0_gram83_right 0 0 4 11 (156381920337462) false = box19941_0_gram85_left := by decide +kernel

private def box19941_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram83_right 0 0 4 11 (156381920337462) true).map Grid.toRows)
private def box19941_0_gram85_right : Option (Grid 12) := box19941_0_gram85_rightRows.map Grid.ofRows
private theorem box19941_0_gram85_right_eq : splitChild? row19941Orientation.signs box19941_0_gram83_right 0 0 4 11 (156381920337462) true = box19941_0_gram85_right := by decide +kernel

private def box19941_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram85_left.bind (run row19941Orientation.signs 3 0xb271b7a1a1b4))).map Grid.toRows)
private def box19941_0_gram86_run0 : Option (Grid 12) := box19941_0_gram86_run0Rows.map Grid.ofRows
private theorem box19941_0_gram86_run0_eq : (box19941_0_gram85_left.bind (run row19941Orientation.signs 3 0xb271b7a1a1b4)) = box19941_0_gram86_run0 := by decide +kernel

private theorem box19941_0_gram86_run : box19941_0_gram85_left.bind (run row19941Orientation.signs 3 0xb271b7a1a1b4) = box19941_0_gram86_run0 :=
  box19941_0_gram86_run0_eq

private def box19941_0_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram86_run0 0 0 3 11 (-132586579960204) false).map Grid.toRows)
private def box19941_0_gram86_left : Option (Grid 12) := box19941_0_gram86_leftRows.map Grid.ofRows
private theorem box19941_0_gram86_left_eq : splitChild? row19941Orientation.signs box19941_0_gram86_run0 0 0 3 11 (-132586579960204) false = box19941_0_gram86_left := by decide +kernel

private def box19941_0_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram86_run0 0 0 3 11 (-132586579960204) true).map Grid.toRows)
private def box19941_0_gram86_right : Option (Grid 12) := box19941_0_gram86_rightRows.map Grid.ofRows
private theorem box19941_0_gram86_right_eq : splitChild? row19941Orientation.signs box19941_0_gram86_run0 0 0 3 11 (-132586579960204) true = box19941_0_gram86_right := by decide +kernel

private def box19941_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram86_left.bind (run row19941Orientation.signs 5 0x41baa1b7a1b4b173b731))).map Grid.toRows)
private def box19941_0_gram87_run0 : Option (Grid 12) := box19941_0_gram87_run0Rows.map Grid.ofRows
private theorem box19941_0_gram87_run0_eq : (box19941_0_gram86_left.bind (run row19941Orientation.signs 5 0x41baa1b7a1b4b173b731)) = box19941_0_gram87_run0 := by decide +kernel

private theorem box19941_0_gram87_run : box19941_0_gram86_left.bind (run row19941Orientation.signs 5 0x41baa1b7a1b4b173b731) = box19941_0_gram87_run0 :=
  box19941_0_gram87_run0_eq

def box19941_0_gram87 : Tree 12 := .close 5 0x41baa1b7a1b4b173b731
private theorem box19941_0_gram87_checked : box19941_0_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram86_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram87_run (by decide +kernel)

private def box19941_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram86_right.bind (run row19941Orientation.signs 4 0x71b3b07370b1b052))).map Grid.toRows)
private def box19941_0_gram88_run0 : Option (Grid 12) := box19941_0_gram88_run0Rows.map Grid.ofRows
private theorem box19941_0_gram88_run0_eq : (box19941_0_gram86_right.bind (run row19941Orientation.signs 4 0x71b3b07370b1b052)) = box19941_0_gram88_run0 := by decide +kernel

private theorem box19941_0_gram88_run : box19941_0_gram86_right.bind (run row19941Orientation.signs 4 0x71b3b07370b1b052) = box19941_0_gram88_run0 :=
  box19941_0_gram88_run0_eq

private def box19941_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram88_run0 0 0 1 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram88_left : Option (Grid 12) := box19941_0_gram88_leftRows.map Grid.ofRows
private theorem box19941_0_gram88_left_eq : splitChild? row19941Orientation.signs box19941_0_gram88_run0 0 0 1 11 (37405218451168) false = box19941_0_gram88_left := by decide +kernel

private def box19941_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram88_run0 0 0 1 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram88_right : Option (Grid 12) := box19941_0_gram88_rightRows.map Grid.ofRows
private theorem box19941_0_gram88_right_eq : splitChild? row19941Orientation.signs box19941_0_gram88_run0 0 0 1 11 (37405218451168) true = box19941_0_gram88_right := by decide +kernel

private def box19941_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram88_left.bind (run row19941Orientation.signs 32 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3845342536052653272b140b184b021b0b7806430321074ba649885b760858675637575b4869487b3b073845360526532504184b021b0b780643085b774b5637575b4b0526052653270b140b1b7a1632074b587b371b3b073b253b0526052753243b172b170b1b7a15041b21074ba43b774b5a1b4753254b172b140b1b731b031))).map Grid.toRows)
private def box19941_0_gram89_run0 : Option (Grid 12) := box19941_0_gram89_run0Rows.map Grid.ofRows
private theorem box19941_0_gram89_run0_eq : (box19941_0_gram88_left.bind (run row19941Orientation.signs 32 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3845342536052653272b140b184b021b0b7806430321074ba649885b760858675637575b4869487b3b073845360526532504184b021b0b780643085b774b5637575b4b0526052653270b140b1b7a1632074b587b371b3b073b253b0526052753243b172b170b1b7a15041b21074ba43b774b5a1b4753254b172b140b1b731b031)) = box19941_0_gram89_run0 := by decide +kernel

private def box19941_0_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram89_run0.bind (run row19941Orientation.signs 32 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3845342536052653272b140b184b021b0b7806430321074ba649885b760858675637575b4869487b3b073845360526532504184b021b0b780643085b774b56375))).map Grid.toRows)
private def box19941_0_gram89_run32 : Option (Grid 12) := box19941_0_gram89_run32Rows.map Grid.ofRows
private theorem box19941_0_gram89_run32_eq : (box19941_0_gram89_run0.bind (run row19941Orientation.signs 32 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3845342536052653272b140b184b021b0b7806430321074ba649885b760858675637575b4869487b3b073845360526532504184b021b0b780643085b774b56375)) = box19941_0_gram89_run32 := by decide +kernel

private def box19941_0_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram89_run32.bind (run row19941Orientation.signs 16 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3))).map Grid.toRows)
private def box19941_0_gram89_run64 : Option (Grid 12) := box19941_0_gram89_run64Rows.map Grid.ofRows
private theorem box19941_0_gram89_run64_eq : (box19941_0_gram89_run32.bind (run row19941Orientation.signs 16 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3)) = box19941_0_gram89_run64 := by decide +kernel

private theorem box19941_0_gram89_run : box19941_0_gram88_left.bind (run row19941Orientation.signs 80 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3845342536052653272b140b184b021b0b7806430321074ba649885b760858675637575b4869487b3b073845360526532504184b021b0b780643085b774b5637575b4b0526052653270b140b1b7a1632074b587b371b3b073b253b0526052753243b172b170b1b7a15041b21074ba43b774b5a1b4753254b172b140b1b731b031) = box19941_0_gram89_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3845342536052653272b140b184b021b0b7806430321074ba649885b760858675637575b4869487b3b073845360526532504184b021b0b780643085b774b5637575b4b0526052653270b140b1b7a1632074b587b371b3b073b253b0526052753243b172b170b1b7a15041b21074ba43b774b5a1b4753254b172b140b1b731b031 box19941_0_gram89_run0_eq (run_from_eq row19941Orientation.signs 32 16 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3845342536052653272b140b184b021b0b7806430321074ba649885b760858675637575b4869487b3b073845360526532504184b021b0b780643085b774b56375 box19941_0_gram89_run32_eq (box19941_0_gram89_run64_eq))

def box19941_0_gram89 : Tree 12 := .close 80 0x65435362653254314360634032406498849642768675637575b4b7a4869487b3845342536052653272b140b184b021b0b7806430321074ba649885b760858675637575b4869487b3b073845360526532504184b021b0b780643085b774b5637575b4b0526052653270b140b1b7a1632074b587b371b3b073b253b0526052753243b172b170b1b7a15041b21074ba43b774b5a1b4753254b172b140b1b731b031
private theorem box19941_0_gram89_checked : box19941_0_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram88_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram89_run (by decide +kernel)

private def box19941_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram88_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731))).map Grid.toRows)
private def box19941_0_gram90_run0 : Option (Grid 12) := box19941_0_gram90_run0Rows.map Grid.ofRows
private theorem box19941_0_gram90_run0_eq : (box19941_0_gram88_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731)) = box19941_0_gram90_run0 := by decide +kernel

private theorem box19941_0_gram90_run : box19941_0_gram88_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731) = box19941_0_gram90_run0 :=
  box19941_0_gram90_run0_eq

def box19941_0_gram90 : Tree 12 := .close 5 0xb07370b1b7a1b051b731
private theorem box19941_0_gram90_checked : box19941_0_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram90_run (by decide +kernel)

def box19941_0_gram88 : Tree 12 := .split 4 0x71b3b07370b1b052 1 11 (37405218451168) box19941_0_gram89 box19941_0_gram90
private theorem box19941_0_gram88_checked : box19941_0_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram86_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram88_run box19941_0_gram88_left_eq box19941_0_gram88_right_eq box19941_0_gram89_checked box19941_0_gram90_checked

def box19941_0_gram86 : Tree 12 := .split 3 0xb271b7a1a1b4 3 11 (-132586579960204) box19941_0_gram87 box19941_0_gram88
private theorem box19941_0_gram86_checked : box19941_0_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram85_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram86_run box19941_0_gram86_left_eq box19941_0_gram86_right_eq box19941_0_gram87_checked box19941_0_gram88_checked

private def box19941_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram85_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4))).map Grid.toRows)
private def box19941_0_gram91_run0 : Option (Grid 12) := box19941_0_gram91_run0Rows.map Grid.ofRows
private theorem box19941_0_gram91_run0_eq : (box19941_0_gram85_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4)) = box19941_0_gram91_run0 := by decide +kernel

private theorem box19941_0_gram91_run : box19941_0_gram85_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4) = box19941_0_gram91_run0 :=
  box19941_0_gram91_run0_eq

private def box19941_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram91_run0 0 0 3 11 (-132586579960204) false).map Grid.toRows)
private def box19941_0_gram91_left : Option (Grid 12) := box19941_0_gram91_leftRows.map Grid.ofRows
private theorem box19941_0_gram91_left_eq : splitChild? row19941Orientation.signs box19941_0_gram91_run0 0 0 3 11 (-132586579960204) false = box19941_0_gram91_left := by decide +kernel

private def box19941_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram91_run0 0 0 3 11 (-132586579960204) true).map Grid.toRows)
private def box19941_0_gram91_right : Option (Grid 12) := box19941_0_gram91_rightRows.map Grid.ofRows
private theorem box19941_0_gram91_right_eq : splitChild? row19941Orientation.signs box19941_0_gram91_run0 0 0 3 11 (-132586579960204) true = box19941_0_gram91_right := by decide +kernel

private def box19941_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram91_left.bind (run row19941Orientation.signs 16 0x817481738143437274524271725175418470874074ba71ba87b3425343b1b731))).map Grid.toRows)
private def box19941_0_gram92_run0 : Option (Grid 12) := box19941_0_gram92_run0Rows.map Grid.ofRows
private theorem box19941_0_gram92_run0_eq : (box19941_0_gram91_left.bind (run row19941Orientation.signs 16 0x817481738143437274524271725175418470874074ba71ba87b3425343b1b731)) = box19941_0_gram92_run0 := by decide +kernel

private theorem box19941_0_gram92_run : box19941_0_gram91_left.bind (run row19941Orientation.signs 16 0x817481738143437274524271725175418470874074ba71ba87b3425343b1b731) = box19941_0_gram92_run0 :=
  box19941_0_gram92_run0_eq

def box19941_0_gram92 : Tree 12 := .close 16 0x817481738143437274524271725175418470874074ba71ba87b3425343b1b731
private theorem box19941_0_gram92_checked : box19941_0_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram91_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram92_run (by decide +kernel)

private def box19941_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram91_right.bind (run row19941Orientation.signs 5 0x84b0b031b073708487b3))).map Grid.toRows)
private def box19941_0_gram93_run0 : Option (Grid 12) := box19941_0_gram93_run0Rows.map Grid.ofRows
private theorem box19941_0_gram93_run0_eq : (box19941_0_gram91_right.bind (run row19941Orientation.signs 5 0x84b0b031b073708487b3)) = box19941_0_gram93_run0 := by decide +kernel

private theorem box19941_0_gram93_run : box19941_0_gram91_right.bind (run row19941Orientation.signs 5 0x84b0b031b073708487b3) = box19941_0_gram93_run0 :=
  box19941_0_gram93_run0_eq

private def box19941_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram93_run0 0 0 4 11 (180177260714721) false).map Grid.toRows)
private def box19941_0_gram93_left : Option (Grid 12) := box19941_0_gram93_leftRows.map Grid.ofRows
private theorem box19941_0_gram93_left_eq : splitChild? row19941Orientation.signs box19941_0_gram93_run0 0 0 4 11 (180177260714721) false = box19941_0_gram93_left := by decide +kernel

private def box19941_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram93_run0 0 0 4 11 (180177260714721) true).map Grid.toRows)
private def box19941_0_gram93_right : Option (Grid 12) := box19941_0_gram93_rightRows.map Grid.ofRows
private theorem box19941_0_gram93_right_eq : splitChild? row19941Orientation.signs box19941_0_gram93_run0 0 0 4 11 (180177260714721) true = box19941_0_gram93_right := by decide +kernel

private def box19941_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram93_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_0_gram94_run0 : Option (Grid 12) := box19941_0_gram94_run0Rows.map Grid.ofRows
private theorem box19941_0_gram94_run0_eq : (box19941_0_gram93_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_0_gram94_run0 := by decide +kernel

private theorem box19941_0_gram94_run : box19941_0_gram93_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_0_gram94_run0 :=
  box19941_0_gram94_run0_eq

def box19941_0_gram94 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_0_gram94_checked : box19941_0_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram93_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram94_run (by decide +kernel)

private def box19941_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram93_right.bind (run row19941Orientation.signs 3 0xb051b031b1a4))).map Grid.toRows)
private def box19941_0_gram95_run0 : Option (Grid 12) := box19941_0_gram95_run0Rows.map Grid.ofRows
private theorem box19941_0_gram95_run0_eq : (box19941_0_gram93_right.bind (run row19941Orientation.signs 3 0xb051b031b1a4)) = box19941_0_gram95_run0 := by decide +kernel

private theorem box19941_0_gram95_run : box19941_0_gram93_right.bind (run row19941Orientation.signs 3 0xb051b031b1a4) = box19941_0_gram95_run0 :=
  box19941_0_gram95_run0_eq

def box19941_0_gram95 : Tree 12 := .close 3 0xb051b031b1a4
private theorem box19941_0_gram95_checked : box19941_0_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram95_run (by decide +kernel)

def box19941_0_gram93 : Tree 12 := .split 5 0x84b0b031b073708487b3 4 11 (180177260714721) box19941_0_gram94 box19941_0_gram95
private theorem box19941_0_gram93_checked : box19941_0_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram91_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram93_run box19941_0_gram93_left_eq box19941_0_gram93_right_eq box19941_0_gram94_checked box19941_0_gram95_checked

def box19941_0_gram91 : Tree 12 := .split 7 0x84b074ba54b1b051b731a1b4b1a4 3 11 (-132586579960204) box19941_0_gram92 box19941_0_gram93
private theorem box19941_0_gram91_checked : box19941_0_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram85_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram91_run box19941_0_gram91_left_eq box19941_0_gram91_right_eq box19941_0_gram92_checked box19941_0_gram93_checked

def box19941_0_gram85 : Tree 12 := .split 0 0x0 4 11 (156381920337462) box19941_0_gram86 box19941_0_gram91
private theorem box19941_0_gram85_checked : box19941_0_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram85_run box19941_0_gram85_left_eq box19941_0_gram85_right_eq box19941_0_gram86_checked box19941_0_gram91_checked

def box19941_0_gram83 : Tree 12 := .split 2 0x54b1b251 3 11 (-156381920337463) box19941_0_gram84 box19941_0_gram85
private theorem box19941_0_gram83_checked : box19941_0_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram83_run box19941_0_gram83_left_eq box19941_0_gram83_right_eq box19941_0_gram84_checked box19941_0_gram85_checked

private def box19941_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram82_right.bind (run row19941Orientation.signs 15 0xb471b783725370327541874084b0b471b74174bab74174ba54b1b051b731))).map Grid.toRows)
private def box19941_0_gram96_run0 : Option (Grid 12) := box19941_0_gram96_run0Rows.map Grid.ofRows
private theorem box19941_0_gram96_run0_eq : (box19941_0_gram82_right.bind (run row19941Orientation.signs 15 0xb471b783725370327541874084b0b471b74174bab74174ba54b1b051b731)) = box19941_0_gram96_run0 := by decide +kernel

private theorem box19941_0_gram96_run : box19941_0_gram82_right.bind (run row19941Orientation.signs 15 0xb471b783725370327541874084b0b471b74174bab74174ba54b1b051b731) = box19941_0_gram96_run0 :=
  box19941_0_gram96_run0_eq

private def box19941_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram96_run0 0 0 3 11 (-156381920337463) false).map Grid.toRows)
private def box19941_0_gram96_left : Option (Grid 12) := box19941_0_gram96_leftRows.map Grid.ofRows
private theorem box19941_0_gram96_left_eq : splitChild? row19941Orientation.signs box19941_0_gram96_run0 0 0 3 11 (-156381920337463) false = box19941_0_gram96_left := by decide +kernel

private def box19941_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram96_run0 0 0 3 11 (-156381920337463) true).map Grid.toRows)
private def box19941_0_gram96_right : Option (Grid 12) := box19941_0_gram96_rightRows.map Grid.ofRows
private theorem box19941_0_gram96_right_eq : splitChild? row19941Orientation.signs box19941_0_gram96_run0 0 0 3 11 (-156381920337463) true = box19941_0_gram96_right := by decide +kernel

private def box19941_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram96_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_0_gram97_run0 : Option (Grid 12) := box19941_0_gram97_run0Rows.map Grid.ofRows
private theorem box19941_0_gram97_run0_eq : (box19941_0_gram96_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_0_gram97_run0 := by decide +kernel

private theorem box19941_0_gram97_run : box19941_0_gram96_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_0_gram97_run0 :=
  box19941_0_gram97_run0_eq

def box19941_0_gram97 : Tree 12 := .close 1 0xb031
private theorem box19941_0_gram97_checked : box19941_0_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram97_run (by decide +kernel)

private def box19941_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram96_right.bind (run row19941Orientation.signs 32 0x41baa1b7b4a7b1a7a1b4b7a4a174b783b471874074ba71bab4a7a1b47084b7838073b47184b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b07384b07084b783b073b47184b08740708487b3b783b073703284b08740))).map Grid.toRows)
private def box19941_0_gram98_run0 : Option (Grid 12) := box19941_0_gram98_run0Rows.map Grid.ofRows
private theorem box19941_0_gram98_run0_eq : (box19941_0_gram96_right.bind (run row19941Orientation.signs 32 0x41baa1b7b4a7b1a7a1b4b7a4a174b783b471874074ba71bab4a7a1b47084b7838073b47184b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b07384b07084b783b073b47184b08740708487b3b783b073703284b08740)) = box19941_0_gram98_run0 := by decide +kernel

private def box19941_0_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram98_run0.bind (run row19941Orientation.signs 20 0x41baa1b7b4a7b1a7a1b4b7a4a174b783b471874074ba71bab4a7a1b47084b7838073b47184b08740))).map Grid.toRows)
private def box19941_0_gram98_run32 : Option (Grid 12) := box19941_0_gram98_run32Rows.map Grid.ofRows
private theorem box19941_0_gram98_run32_eq : (box19941_0_gram98_run0.bind (run row19941Orientation.signs 20 0x41baa1b7b4a7b1a7a1b4b7a4a174b783b471874074ba71bab4a7a1b47084b7838073b47184b08740)) = box19941_0_gram98_run32 := by decide +kernel

private theorem box19941_0_gram98_run : box19941_0_gram96_right.bind (run row19941Orientation.signs 52 0x41baa1b7b4a7b1a7a1b4b7a4a174b783b471874074ba71bab4a7a1b47084b7838073b47184b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b07384b07084b783b073b47184b08740708487b3b783b073703284b08740) = box19941_0_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x41baa1b7b4a7b1a7a1b4b7a4a174b783b471874074ba71bab4a7a1b47084b7838073b47184b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b07384b07084b783b073b47184b08740708487b3b783b073703284b08740 box19941_0_gram98_run0_eq (box19941_0_gram98_run32_eq)

def box19941_0_gram98 : Tree 12 := .close 52 0x41baa1b7b4a7b1a7a1b4b7a4a174b783b471874074ba71bab4a7a1b47084b7838073b47184b0874074bab4a77084b783b073b47184b0874074bab4a77084b783b073b47184b087407084b07384b07084b783b073b47184b08740708487b3b783b073703284b08740
private theorem box19941_0_gram98_checked : box19941_0_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram96_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram98_run (by decide +kernel)

def box19941_0_gram96 : Tree 12 := .split 15 0xb471b783725370327541874084b0b471b74174bab74174ba54b1b051b731 3 11 (-156381920337463) box19941_0_gram97 box19941_0_gram98
private theorem box19941_0_gram96_checked : box19941_0_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram96_run box19941_0_gram96_left_eq box19941_0_gram96_right_eq box19941_0_gram97_checked box19941_0_gram98_checked

def box19941_0_gram82 : Tree 12 := .split 0 0x0 1 11 (61200558828427) box19941_0_gram83 box19941_0_gram96
theorem box19941_0_gram82_checked : box19941_0_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram82_run box19941_0_gram82_left_eq box19941_0_gram82_right_eq box19941_0_gram83_checked box19941_0_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
