module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_27_gram178_run : box19941_27_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram2_right

private def box19941_27_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram2_right 0 0 4 11 (163777510561230) false).map Grid.toRows)
private def box19941_27_gram178_left : Option (Grid 12) := box19941_27_gram178_leftRows.map Grid.ofRows
private theorem box19941_27_gram178_left_eq : splitChild? row19941Orientation.signs box19941_27_gram2_right 0 0 4 11 (163777510561230) false = box19941_27_gram178_left := by decide +kernel

private def box19941_27_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram2_right 0 0 4 11 (163777510561230) true).map Grid.toRows)
private def box19941_27_gram178_right : Option (Grid 12) := box19941_27_gram178_rightRows.map Grid.ofRows
private theorem box19941_27_gram178_right_eq : splitChild? row19941Orientation.signs box19941_27_gram2_right 0 0 4 11 (163777510561230) true = box19941_27_gram178_right := by decide +kernel

private theorem box19941_27_gram179_run : box19941_27_gram178_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram178_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram178_left

private def box19941_27_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram178_left 0 0 1 11 (73412560012546) false).map Grid.toRows)
private def box19941_27_gram179_left : Option (Grid 12) := box19941_27_gram179_leftRows.map Grid.ofRows
private theorem box19941_27_gram179_left_eq : splitChild? row19941Orientation.signs box19941_27_gram178_left 0 0 1 11 (73412560012546) false = box19941_27_gram179_left := by decide +kernel

private def box19941_27_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram178_left 0 0 1 11 (73412560012546) true).map Grid.toRows)
private def box19941_27_gram179_right : Option (Grid 12) := box19941_27_gram179_rightRows.map Grid.ofRows
private theorem box19941_27_gram179_right_eq : splitChild? row19941Orientation.signs box19941_27_gram178_left 0 0 1 11 (73412560012546) true = box19941_27_gram179_right := by decide +kernel

private def box19941_27_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram179_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_27_gram180_run0 : Option (Grid 12) := box19941_27_gram180_run0Rows.map Grid.ofRows
private theorem box19941_27_gram180_run0_eq : (box19941_27_gram179_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_27_gram180_run0 := by decide +kernel

private theorem box19941_27_gram180_run : box19941_27_gram179_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_27_gram180_run0 :=
  box19941_27_gram180_run0_eq

private def box19941_27_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram180_run0 0 0 3 11 (-163777510561231) false).map Grid.toRows)
private def box19941_27_gram180_left : Option (Grid 12) := box19941_27_gram180_leftRows.map Grid.ofRows
private theorem box19941_27_gram180_left_eq : splitChild? row19941Orientation.signs box19941_27_gram180_run0 0 0 3 11 (-163777510561231) false = box19941_27_gram180_left := by decide +kernel

private def box19941_27_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram180_run0 0 0 3 11 (-163777510561231) true).map Grid.toRows)
private def box19941_27_gram180_right : Option (Grid 12) := box19941_27_gram180_rightRows.map Grid.ofRows
private theorem box19941_27_gram180_right_eq : splitChild? row19941Orientation.signs box19941_27_gram180_run0 0 0 3 11 (-163777510561231) true = box19941_27_gram180_right := by decide +kernel

private def box19941_27_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram180_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731))).map Grid.toRows)
private def box19941_27_gram181_run0 : Option (Grid 12) := box19941_27_gram181_run0Rows.map Grid.ofRows
private theorem box19941_27_gram181_run0_eq : (box19941_27_gram180_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731)) = box19941_27_gram181_run0 := by decide +kernel

private theorem box19941_27_gram181_run : box19941_27_gram180_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731) = box19941_27_gram181_run0 :=
  box19941_27_gram181_run0_eq

def box19941_27_gram181 : Tree 12 := .close 3 0xb031b1a7b731
private theorem box19941_27_gram181_checked : box19941_27_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram180_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram181_run (by decide +kernel)

private theorem box19941_27_gram182_run : box19941_27_gram180_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram180_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram180_right

private def box19941_27_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram180_right 0 0 1 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram182_left : Option (Grid 12) := box19941_27_gram182_leftRows.map Grid.ofRows
private theorem box19941_27_gram182_left_eq : splitChild? row19941Orientation.signs box19941_27_gram180_right 0 0 1 11 (50821322375375) false = box19941_27_gram182_left := by decide +kernel

private def box19941_27_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram180_right 0 0 1 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram182_right : Option (Grid 12) := box19941_27_gram182_rightRows.map Grid.ofRows
private theorem box19941_27_gram182_right_eq : splitChild? row19941Orientation.signs box19941_27_gram180_right 0 0 1 11 (50821322375375) true = box19941_27_gram182_right := by decide +kernel

private def box19941_27_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram182_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731))).map Grid.toRows)
private def box19941_27_gram183_run0 : Option (Grid 12) := box19941_27_gram183_run0Rows.map Grid.ofRows
private theorem box19941_27_gram183_run0_eq : (box19941_27_gram182_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731)) = box19941_27_gram183_run0 := by decide +kernel

private theorem box19941_27_gram183_run : box19941_27_gram182_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731) = box19941_27_gram183_run0 :=
  box19941_27_gram183_run0_eq

private def box19941_27_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram183_run0 0 0 3 11 (-141186272924060) false).map Grid.toRows)
private def box19941_27_gram183_left : Option (Grid 12) := box19941_27_gram183_leftRows.map Grid.ofRows
private theorem box19941_27_gram183_left_eq : splitChild? row19941Orientation.signs box19941_27_gram183_run0 0 0 3 11 (-141186272924060) false = box19941_27_gram183_left := by decide +kernel

private def box19941_27_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram183_run0 0 0 3 11 (-141186272924060) true).map Grid.toRows)
private def box19941_27_gram183_right : Option (Grid 12) := box19941_27_gram183_rightRows.map Grid.ofRows
private theorem box19941_27_gram183_right_eq : splitChild? row19941Orientation.signs box19941_27_gram183_run0 0 0 3 11 (-141186272924060) true = box19941_27_gram183_right := by decide +kernel

private def box19941_27_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram183_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731))).map Grid.toRows)
private def box19941_27_gram184_run0 : Option (Grid 12) := box19941_27_gram184_run0Rows.map Grid.ofRows
private theorem box19941_27_gram184_run0_eq : (box19941_27_gram183_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731)) = box19941_27_gram184_run0 := by decide +kernel

private theorem box19941_27_gram184_run : box19941_27_gram183_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731) = box19941_27_gram184_run0 :=
  box19941_27_gram184_run0_eq

def box19941_27_gram184 : Tree 12 := .close 6 0x72517541723174ba71bab731
private theorem box19941_27_gram184_checked : box19941_27_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram183_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram184_run (by decide +kernel)

private theorem box19941_27_gram185_run : box19941_27_gram183_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram183_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram183_right

private def box19941_27_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram183_right 0 0 4 11 (141186272924059) false).map Grid.toRows)
private def box19941_27_gram185_left : Option (Grid 12) := box19941_27_gram185_leftRows.map Grid.ofRows
private theorem box19941_27_gram185_left_eq : splitChild? row19941Orientation.signs box19941_27_gram183_right 0 0 4 11 (141186272924059) false = box19941_27_gram185_left := by decide +kernel

private def box19941_27_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram183_right 0 0 4 11 (141186272924059) true).map Grid.toRows)
private def box19941_27_gram185_right : Option (Grid 12) := box19941_27_gram185_rightRows.map Grid.ofRows
private theorem box19941_27_gram185_right_eq : splitChild? row19941Orientation.signs box19941_27_gram183_right 0 0 4 11 (141186272924059) true = box19941_27_gram185_right := by decide +kernel

private def box19941_27_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram185_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741))).map Grid.toRows)
private def box19941_27_gram186_run0 : Option (Grid 12) := box19941_27_gram186_run0Rows.map Grid.ofRows
private theorem box19941_27_gram186_run0_eq : (box19941_27_gram185_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741)) = box19941_27_gram186_run0 := by decide +kernel

private theorem box19941_27_gram186_run : box19941_27_gram185_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741) = box19941_27_gram186_run0 :=
  box19941_27_gram186_run0_eq

def box19941_27_gram186 : Tree 12 := .close 3 0xb1a7a1b4b741
private theorem box19941_27_gram186_checked : box19941_27_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram186_run (by decide +kernel)

private def box19941_27_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram185_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4))).map Grid.toRows)
private def box19941_27_gram187_run0 : Option (Grid 12) := box19941_27_gram187_run0Rows.map Grid.ofRows
private theorem box19941_27_gram187_run0_eq : (box19941_27_gram185_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4)) = box19941_27_gram187_run0 := by decide +kernel

private theorem box19941_27_gram187_run : box19941_27_gram185_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4) = box19941_27_gram187_run0 :=
  box19941_27_gram187_run0_eq

def box19941_27_gram187 : Tree 12 := .close 4 0xb7a1b74174baa1b4
private theorem box19941_27_gram187_checked : box19941_27_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram187_run (by decide +kernel)

def box19941_27_gram185 : Tree 12 := .split 0 0x0 4 11 (141186272924059) box19941_27_gram186 box19941_27_gram187
private theorem box19941_27_gram185_checked : box19941_27_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram183_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram185_run box19941_27_gram185_left_eq box19941_27_gram185_right_eq box19941_27_gram186_checked box19941_27_gram187_checked

def box19941_27_gram183 : Tree 12 := .split 4 0x74baa1b454b1b731 3 11 (-141186272924060) box19941_27_gram184 box19941_27_gram185
private theorem box19941_27_gram183_checked : box19941_27_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram182_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram183_run box19941_27_gram183_left_eq box19941_27_gram183_right_eq box19941_27_gram184_checked box19941_27_gram185_checked

private def box19941_27_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram182_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_27_gram188_run0 : Option (Grid 12) := box19941_27_gram188_run0Rows.map Grid.ofRows
private theorem box19941_27_gram188_run0_eq : (box19941_27_gram182_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_27_gram188_run0 := by decide +kernel

private theorem box19941_27_gram188_run : box19941_27_gram182_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_27_gram188_run0 :=
  box19941_27_gram188_run0_eq

def box19941_27_gram188 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_27_gram188_checked : box19941_27_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram182_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram188_run (by decide +kernel)

def box19941_27_gram182 : Tree 12 := .split 0 0x0 1 11 (50821322375375) box19941_27_gram183 box19941_27_gram188
private theorem box19941_27_gram182_checked : box19941_27_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram180_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram182_run box19941_27_gram182_left_eq box19941_27_gram182_right_eq box19941_27_gram183_checked box19941_27_gram188_checked

def box19941_27_gram180 : Tree 12 := .split 1 0xa1b4 3 11 (-163777510561231) box19941_27_gram181 box19941_27_gram182
private theorem box19941_27_gram180_checked : box19941_27_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram179_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram180_run box19941_27_gram180_left_eq box19941_27_gram180_right_eq box19941_27_gram181_checked box19941_27_gram182_checked

private def box19941_27_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram179_right.bind (run row19941Orientation.signs 17 0x64b984b964a797b4b974b67472536571b741754174bab74174ba54b143b1b731b031))).map Grid.toRows)
private def box19941_27_gram189_run0 : Option (Grid 12) := box19941_27_gram189_run0Rows.map Grid.ofRows
private theorem box19941_27_gram189_run0_eq : (box19941_27_gram179_right.bind (run row19941Orientation.signs 17 0x64b984b964a797b4b974b67472536571b741754174bab74174ba54b143b1b731b031)) = box19941_27_gram189_run0 := by decide +kernel

private theorem box19941_27_gram189_run : box19941_27_gram179_right.bind (run row19941Orientation.signs 17 0x64b984b964a797b4b974b67472536571b741754174bab74174ba54b143b1b731b031) = box19941_27_gram189_run0 :=
  box19941_27_gram189_run0_eq

private def box19941_27_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram189_run0 0 0 3 11 (-156704294331881) false).map Grid.toRows)
private def box19941_27_gram189_left : Option (Grid 12) := box19941_27_gram189_leftRows.map Grid.ofRows
private theorem box19941_27_gram189_left_eq : splitChild? row19941Orientation.signs box19941_27_gram189_run0 0 0 3 11 (-156704294331881) false = box19941_27_gram189_left := by decide +kernel

private def box19941_27_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram189_run0 0 0 3 11 (-156704294331881) true).map Grid.toRows)
private def box19941_27_gram189_right : Option (Grid 12) := box19941_27_gram189_rightRows.map Grid.ofRows
private theorem box19941_27_gram189_right_eq : splitChild? row19941Orientation.signs box19941_27_gram189_run0 0 0 3 11 (-156704294331881) true = box19941_27_gram189_right := by decide +kernel

private def box19941_27_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram189_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram190_run0 : Option (Grid 12) := box19941_27_gram190_run0Rows.map Grid.ofRows
private theorem box19941_27_gram190_run0_eq : (box19941_27_gram189_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram190_run0 := by decide +kernel

private theorem box19941_27_gram190_run : box19941_27_gram189_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram190_run0 :=
  box19941_27_gram190_run0_eq

def box19941_27_gram190 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram190_checked : box19941_27_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram189_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram190_run (by decide +kernel)

private def box19941_27_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram189_right.bind (run row19941Orientation.signs 32 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b0916081976192618741502184b02130321061b963b8b6a721967094a674917490626152653292b1b6918691608197614031612064b961b960b963b8b6a7b265a674907480739062b69186914391648170819271904186a76194a674917480736152653270818471874163b89184b6748174a8b3b0738471874064b993b8a3b77084b67487b381b3))).map Grid.toRows)
private def box19941_27_gram191_run0 : Option (Grid 12) := box19941_27_gram191_run0Rows.map Grid.ofRows
private theorem box19941_27_gram191_run0_eq : (box19941_27_gram189_right.bind (run row19941Orientation.signs 32 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b0916081976192618741502184b02130321061b963b8b6a721967094a674917490626152653292b1b6918691608197614031612064b961b960b963b8b6a7b265a674907480739062b69186914391648170819271904186a76194a674917480736152653270818471874163b89184b6748174a8b3b0738471874064b993b8a3b77084b67487b381b3)) = box19941_27_gram191_run0 := by decide +kernel

private def box19941_27_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram191_run0.bind (run row19941Orientation.signs 32 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b0916081976192618741502184b02130321061b963b8b6a721967094a674917490626152653292b1b6918691608197614031612064b961b960b963b8b6a7b265a674907480739062))).map Grid.toRows)
private def box19941_27_gram191_run32 : Option (Grid 12) := box19941_27_gram191_run32Rows.map Grid.ofRows
private theorem box19941_27_gram191_run32_eq : (box19941_27_gram191_run0.bind (run row19941Orientation.signs 32 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b0916081976192618741502184b02130321061b963b8b6a721967094a674917490626152653292b1b6918691608197614031612064b961b960b963b8b6a7b265a674907480739062)) = box19941_27_gram191_run32 := by decide +kernel

private def box19941_27_gram191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram191_run32.bind (run row19941Orientation.signs 32 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b091608197619261))).map Grid.toRows)
private def box19941_27_gram191_run64 : Option (Grid 12) := box19941_27_gram191_run64Rows.map Grid.ofRows
private theorem box19941_27_gram191_run64_eq : (box19941_27_gram191_run32.bind (run row19941Orientation.signs 32 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b091608197619261)) = box19941_27_gram191_run64 := by decide +kernel

private def box19941_27_gram191_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram191_run64.bind (run row19941Orientation.signs 3 0x431040977094))).map Grid.toRows)
private def box19941_27_gram191_run96 : Option (Grid 12) := box19941_27_gram191_run96Rows.map Grid.ofRows
private theorem box19941_27_gram191_run96_eq : (box19941_27_gram191_run64.bind (run row19941Orientation.signs 3 0x431040977094)) = box19941_27_gram191_run96 := by decide +kernel

private theorem box19941_27_gram191_run : box19941_27_gram189_right.bind (run row19941Orientation.signs 99 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b0916081976192618741502184b02130321061b963b8b6a721967094a674917490626152653292b1b6918691608197614031612064b961b960b963b8b6a7b265a674907480739062b69186914391648170819271904186a76194a674917480736152653270818471874163b89184b6748174a8b3b0738471874064b993b8a3b77084b67487b381b3) = box19941_27_gram191_run96 :=
  run_from_eq row19941Orientation.signs 32 67 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b0916081976192618741502184b02130321061b963b8b6a721967094a674917490626152653292b1b6918691608197614031612064b961b960b963b8b6a7b265a674907480739062b69186914391648170819271904186a76194a674917480736152653270818471874163b89184b6748174a8b3b0738471874064b993b8a3b77084b67487b381b3 box19941_27_gram191_run0_eq (run_from_eq row19941Orientation.signs 32 35 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b0916081976192618741502184b02130321061b963b8b6a721967094a674917490626152653292b1b6918691608197614031612064b961b960b963b8b6a7b265a674907480739062 box19941_27_gram191_run32_eq (run_from_eq row19941Orientation.signs 32 3 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b091608197619261 box19941_27_gram191_run64_eq (box19941_27_gram191_run96_eq)))

def box19941_27_gram191 : Tree 12 := .close 99 0x4310409770949062605243b1608140819261502184b08190974021306120321061b960b9b6a72196b194b97491749074b783807390626152605265328691b0916081976192618741502184b02130321061b963b8b6a721967094a674917490626152653292b1b6918691608197614031612064b961b960b963b8b6a7b265a674907480739062b69186914391648170819271904186a76194a674917480736152653270818471874163b89184b6748174a8b3b0738471874064b993b8a3b77084b67487b381b3
private theorem box19941_27_gram191_checked : box19941_27_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram189_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram191_run (by decide +kernel)

def box19941_27_gram189 : Tree 12 := .split 17 0x64b984b964a797b4b974b67472536571b741754174bab74174ba54b143b1b731b031 3 11 (-156704294331881) box19941_27_gram190 box19941_27_gram191
private theorem box19941_27_gram189_checked : box19941_27_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram179_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram189_run box19941_27_gram189_left_eq box19941_27_gram189_right_eq box19941_27_gram190_checked box19941_27_gram191_checked

def box19941_27_gram179 : Tree 12 := .split 0 0x0 1 11 (73412560012546) box19941_27_gram180 box19941_27_gram189
private theorem box19941_27_gram179_checked : box19941_27_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram179_run box19941_27_gram179_left_eq box19941_27_gram179_right_eq box19941_27_gram180_checked box19941_27_gram189_checked

private def box19941_27_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram178_right.bind (run row19941Orientation.signs 3 0x74bab731b1a4))).map Grid.toRows)
private def box19941_27_gram192_run0 : Option (Grid 12) := box19941_27_gram192_run0Rows.map Grid.ofRows
private theorem box19941_27_gram192_run0_eq : (box19941_27_gram178_right.bind (run row19941Orientation.signs 3 0x74bab731b1a4)) = box19941_27_gram192_run0 := by decide +kernel

private theorem box19941_27_gram192_run : box19941_27_gram178_right.bind (run row19941Orientation.signs 3 0x74bab731b1a4) = box19941_27_gram192_run0 :=
  box19941_27_gram192_run0_eq

private def box19941_27_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram192_run0 0 0 3 11 (-161831689518329) false).map Grid.toRows)
private def box19941_27_gram192_left : Option (Grid 12) := box19941_27_gram192_leftRows.map Grid.ofRows
private theorem box19941_27_gram192_left_eq : splitChild? row19941Orientation.signs box19941_27_gram192_run0 0 0 3 11 (-161831689518329) false = box19941_27_gram192_left := by decide +kernel

private def box19941_27_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram192_run0 0 0 3 11 (-161831689518329) true).map Grid.toRows)
private def box19941_27_gram192_right : Option (Grid 12) := box19941_27_gram192_rightRows.map Grid.ofRows
private theorem box19941_27_gram192_right_eq : splitChild? row19941Orientation.signs box19941_27_gram192_run0 0 0 3 11 (-161831689518329) true = box19941_27_gram192_right := by decide +kernel

private def box19941_27_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram192_left.bind (run row19941Orientation.signs 6 0xb398b9a7a9b497b493b4b731))).map Grid.toRows)
private def box19941_27_gram193_run0 : Option (Grid 12) := box19941_27_gram193_run0Rows.map Grid.ofRows
private theorem box19941_27_gram193_run0_eq : (box19941_27_gram192_left.bind (run row19941Orientation.signs 6 0xb398b9a7a9b497b493b4b731)) = box19941_27_gram193_run0 := by decide +kernel

private theorem box19941_27_gram193_run : box19941_27_gram192_left.bind (run row19941Orientation.signs 6 0xb398b9a7a9b497b493b4b731) = box19941_27_gram193_run0 :=
  box19941_27_gram193_run0_eq

def box19941_27_gram193 : Tree 12 := .close 6 0xb398b9a7a9b497b493b4b731
private theorem box19941_27_gram193_checked : box19941_27_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram192_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram193_run (by decide +kernel)

private def box19941_27_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram192_right.bind (run row19941Orientation.signs 22 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b987b3))).map Grid.toRows)
private def box19941_27_gram194_run0 : Option (Grid 12) := box19941_27_gram194_run0Rows.map Grid.ofRows
private theorem box19941_27_gram194_run0_eq : (box19941_27_gram192_right.bind (run row19941Orientation.signs 22 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b987b3)) = box19941_27_gram194_run0 := by decide +kernel

private theorem box19941_27_gram194_run : box19941_27_gram192_right.bind (run row19941Orientation.signs 22 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b987b3) = box19941_27_gram194_run0 :=
  box19941_27_gram194_run0_eq

private def box19941_27_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram194_run0 0 0 1 11 (76104562398039) false).map Grid.toRows)
private def box19941_27_gram194_left : Option (Grid 12) := box19941_27_gram194_leftRows.map Grid.ofRows
private theorem box19941_27_gram194_left_eq : splitChild? row19941Orientation.signs box19941_27_gram194_run0 0 0 1 11 (76104562398039) false = box19941_27_gram194_left := by decide +kernel

private def box19941_27_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram194_run0 0 0 1 11 (76104562398039) true).map Grid.toRows)
private def box19941_27_gram194_right : Option (Grid 12) := box19941_27_gram194_rightRows.map Grid.ofRows
private theorem box19941_27_gram194_right_eq : splitChild? row19941Orientation.signs box19941_27_gram194_run0 0 0 1 11 (76104562398039) true = box19941_27_gram194_right := by decide +kernel

private def box19941_27_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram194_left.bind (run row19941Orientation.signs 17 0xb794b7839741874074ba74b9b794b7839741874074ba84b974b991b4b9847084b731))).map Grid.toRows)
private def box19941_27_gram195_run0 : Option (Grid 12) := box19941_27_gram195_run0Rows.map Grid.ofRows
private theorem box19941_27_gram195_run0_eq : (box19941_27_gram194_left.bind (run row19941Orientation.signs 17 0xb794b7839741874074ba74b9b794b7839741874074ba84b974b991b4b9847084b731)) = box19941_27_gram195_run0 := by decide +kernel

private theorem box19941_27_gram195_run : box19941_27_gram194_left.bind (run row19941Orientation.signs 17 0xb794b7839741874074ba74b9b794b7839741874074ba84b974b991b4b9847084b731) = box19941_27_gram195_run0 :=
  box19941_27_gram195_run0_eq

def box19941_27_gram195 : Tree 12 := .close 17 0xb794b7839741874074ba74b9b794b7839741874074ba84b974b991b4b9847084b731
private theorem box19941_27_gram195_checked : box19941_27_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram194_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram195_run (by decide +kernel)

private def box19941_27_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram194_right.bind (run row19941Orientation.signs 3 0x74ba74b9b731))).map Grid.toRows)
private def box19941_27_gram196_run0 : Option (Grid 12) := box19941_27_gram196_run0Rows.map Grid.ofRows
private theorem box19941_27_gram196_run0_eq : (box19941_27_gram194_right.bind (run row19941Orientation.signs 3 0x74ba74b9b731)) = box19941_27_gram196_run0 := by decide +kernel

private theorem box19941_27_gram196_run : box19941_27_gram194_right.bind (run row19941Orientation.signs 3 0x74ba74b9b731) = box19941_27_gram196_run0 :=
  box19941_27_gram196_run0_eq

def box19941_27_gram196 : Tree 12 := .close 3 0x74ba74b9b731
private theorem box19941_27_gram196_checked : box19941_27_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram196_run (by decide +kernel)

def box19941_27_gram194 : Tree 12 := .split 22 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b987b3 1 11 (76104562398039) box19941_27_gram195 box19941_27_gram196
private theorem box19941_27_gram194_checked : box19941_27_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram192_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram194_run box19941_27_gram194_left_eq box19941_27_gram194_right_eq box19941_27_gram195_checked box19941_27_gram196_checked

def box19941_27_gram192 : Tree 12 := .split 3 0x74bab731b1a4 3 11 (-161831689518329) box19941_27_gram193 box19941_27_gram194
private theorem box19941_27_gram192_checked : box19941_27_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram178_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram192_run box19941_27_gram192_left_eq box19941_27_gram192_right_eq box19941_27_gram193_checked box19941_27_gram194_checked

def box19941_27_gram178 : Tree 12 := .split 0 0x0 4 11 (163777510561230) box19941_27_gram179 box19941_27_gram192
theorem box19941_27_gram178_checked : box19941_27_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram178_run box19941_27_gram178_left_eq box19941_27_gram178_right_eq box19941_27_gram179_checked box19941_27_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
