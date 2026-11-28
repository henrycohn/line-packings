module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_15_gram185_run : box29512_15_gram161_right.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram161_right :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram161_right

private def box29512_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram161_right 0 0 0 8 (198702296769904) false).map Grid.toRows)
private def box29512_15_gram185_left : Option (Grid 12) := box29512_15_gram185_leftRows.map Grid.ofRows
private theorem box29512_15_gram185_left_eq : splitChild? row29512Orientation.signs box29512_15_gram161_right 0 0 0 8 (198702296769904) false = box29512_15_gram185_left := by decide +kernel

private def box29512_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram161_right 0 0 0 8 (198702296769904) true).map Grid.toRows)
private def box29512_15_gram185_right : Option (Grid 12) := box29512_15_gram185_rightRows.map Grid.ofRows
private theorem box29512_15_gram185_right_eq : splitChild? row29512Orientation.signs box29512_15_gram161_right 0 0 0 8 (198702296769904) true = box29512_15_gram185_right := by decide +kernel

private def box29512_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram185_left.bind (run row29512Orientation.signs 9 0xa187a7846472768187408742428081408130))).map Grid.toRows)
private def box29512_15_gram186_run0 : Option (Grid 12) := box29512_15_gram186_run0Rows.map Grid.ofRows
private theorem box29512_15_gram186_run0_eq : (box29512_15_gram185_left.bind (run row29512Orientation.signs 9 0xa187a7846472768187408742428081408130)) = box29512_15_gram186_run0 := by decide +kernel

private theorem box29512_15_gram186_run : box29512_15_gram185_left.bind (run row29512Orientation.signs 9 0xa187a7846472768187408742428081408130) = box29512_15_gram186_run0 :=
  box29512_15_gram186_run0_eq

private def box29512_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram186_run0 0 0 4 8 (-80451446055557) false).map Grid.toRows)
private def box29512_15_gram186_left : Option (Grid 12) := box29512_15_gram186_leftRows.map Grid.ofRows
private theorem box29512_15_gram186_left_eq : splitChild? row29512Orientation.signs box29512_15_gram186_run0 0 0 4 8 (-80451446055557) false = box29512_15_gram186_left := by decide +kernel

private def box29512_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram186_run0 0 0 4 8 (-80451446055557) true).map Grid.toRows)
private def box29512_15_gram186_right : Option (Grid 12) := box29512_15_gram186_rightRows.map Grid.ofRows
private theorem box29512_15_gram186_right_eq : splitChild? row29512Orientation.signs box29512_15_gram186_run0 0 0 4 8 (-80451446055557) true = box29512_15_gram186_right := by decide +kernel

private def box29512_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram186_left.bind (run row29512Orientation.signs 10 0x61a5a68476846184648161a5a651a18461848140))).map Grid.toRows)
private def box29512_15_gram187_run0 : Option (Grid 12) := box29512_15_gram187_run0Rows.map Grid.ofRows
private theorem box29512_15_gram187_run0_eq : (box29512_15_gram186_left.bind (run row29512Orientation.signs 10 0x61a5a68476846184648161a5a651a18461848140)) = box29512_15_gram187_run0 := by decide +kernel

private theorem box29512_15_gram187_run : box29512_15_gram186_left.bind (run row29512Orientation.signs 10 0x61a5a68476846184648161a5a651a18461848140) = box29512_15_gram187_run0 :=
  box29512_15_gram187_run0_eq

private def box29512_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram187_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram187_left : Option (Grid 12) := box29512_15_gram187_leftRows.map Grid.ofRows
private theorem box29512_15_gram187_left_eq : splitChild? row29512Orientation.signs box29512_15_gram187_run0 0 0 0 8 (193204016330137) false = box29512_15_gram187_left := by decide +kernel

private def box29512_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram187_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram187_right : Option (Grid 12) := box29512_15_gram187_rightRows.map Grid.ofRows
private theorem box29512_15_gram187_right_eq : splitChild? row29512Orientation.signs box29512_15_gram187_run0 0 0 0 8 (193204016330137) true = box29512_15_gram187_right := by decide +kernel

private def box29512_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram187_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648161a5a684a184718491836472874286426481428083408140))).map Grid.toRows)
private def box29512_15_gram188_run0 : Option (Grid 12) := box29512_15_gram188_run0Rows.map Grid.ofRows
private theorem box29512_15_gram188_run0_eq : (box29512_15_gram187_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648161a5a684a184718491836472874286426481428083408140)) = box29512_15_gram188_run0 := by decide +kernel

private theorem box29512_15_gram188_run : box29512_15_gram187_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648161a5a684a184718491836472874286426481428083408140) = box29512_15_gram188_run0 :=
  box29512_15_gram188_run0_eq

def box29512_15_gram188 : Tree 12 := .close 19 0x76b996b797b6768497819681648161a5a684a184718491836472874286426481428083408140
private theorem box29512_15_gram188_checked : box29512_15_gram188.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram187_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram188_run (by decide +kernel)

private def box29512_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram187_right.bind (run row29512Orientation.signs 32 0x7064708260826472768164818671876176b996b797b661a576848642978196816481a65161a5a684a184718461846084918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_15_gram189_run0 : Option (Grid 12) := box29512_15_gram189_run0Rows.map Grid.ofRows
private theorem box29512_15_gram189_run0_eq : (box29512_15_gram187_right.bind (run row29512Orientation.signs 32 0x7064708260826472768164818671876176b996b797b661a576848642978196816481a65161a5a684a184718461846084918364728742864264814280874083408140)) = box29512_15_gram189_run0 := by decide +kernel

private def box29512_15_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram189_run0.bind (run row29512Orientation.signs 1 0x7064))).map Grid.toRows)
private def box29512_15_gram189_run32 : Option (Grid 12) := box29512_15_gram189_run32Rows.map Grid.ofRows
private theorem box29512_15_gram189_run32_eq : (box29512_15_gram189_run0.bind (run row29512Orientation.signs 1 0x7064)) = box29512_15_gram189_run32 := by decide +kernel

private theorem box29512_15_gram189_run : box29512_15_gram187_right.bind (run row29512Orientation.signs 33 0x7064708260826472768164818671876176b996b797b661a576848642978196816481a65161a5a684a184718461846084918364728742864264814280874083408140) = box29512_15_gram189_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x7064708260826472768164818671876176b996b797b661a576848642978196816481a65161a5a684a184718461846084918364728742864264814280874083408140 box29512_15_gram189_run0_eq (box29512_15_gram189_run32_eq)

def box29512_15_gram189 : Tree 12 := .close 33 0x7064708260826472768164818671876176b996b797b661a576848642978196816481a65161a5a684a184718461846084918364728742864264814280874083408140
private theorem box29512_15_gram189_checked : box29512_15_gram189.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram187_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram189_run (by decide +kernel)

def box29512_15_gram187 : Tree 12 := .split 10 0x61a5a68476846184648161a5a651a18461848140 0 8 (193204016330137) box29512_15_gram188 box29512_15_gram189
private theorem box29512_15_gram187_checked : box29512_15_gram187.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram186_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram187_run box29512_15_gram187_left_eq box29512_15_gram187_right_eq box29512_15_gram188_checked box29512_15_gram189_checked

private def box29512_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram186_right.bind (run row29512Orientation.signs 17 0x61a5a68461846481648761a5a6847684648161a5a184718461849183874083408140))).map Grid.toRows)
private def box29512_15_gram190_run0 : Option (Grid 12) := box29512_15_gram190_run0Rows.map Grid.ofRows
private theorem box29512_15_gram190_run0_eq : (box29512_15_gram186_right.bind (run row29512Orientation.signs 17 0x61a5a68461846481648761a5a6847684648161a5a184718461849183874083408140)) = box29512_15_gram190_run0 := by decide +kernel

private theorem box29512_15_gram190_run : box29512_15_gram186_right.bind (run row29512Orientation.signs 17 0x61a5a68461846481648761a5a6847684648161a5a184718461849183874083408140) = box29512_15_gram190_run0 :=
  box29512_15_gram190_run0_eq

private def box29512_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram190_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram190_left : Option (Grid 12) := box29512_15_gram190_leftRows.map Grid.ofRows
private theorem box29512_15_gram190_left_eq : splitChild? row29512Orientation.signs box29512_15_gram190_run0 0 0 0 8 (193204016330137) false = box29512_15_gram190_left := by decide +kernel

private def box29512_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram190_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram190_right : Option (Grid 12) := box29512_15_gram190_rightRows.map Grid.ofRows
private theorem box29512_15_gram190_right_eq : splitChild? row29512Orientation.signs box29512_15_gram190_run0 0 0 0 8 (193204016330137) true = box29512_15_gram190_right := by decide +kernel

private def box29512_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram190_left.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968191836472874286426481428083408140))).map Grid.toRows)
private def box29512_15_gram191_run0 : Option (Grid 12) := box29512_15_gram191_run0Rows.map Grid.ofRows
private theorem box29512_15_gram191_run0_eq : (box29512_15_gram190_left.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968191836472874286426481428083408140)) = box29512_15_gram191_run0 := by decide +kernel

private theorem box29512_15_gram191_run : box29512_15_gram190_left.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968191836472874286426481428083408140) = box29512_15_gram191_run0 :=
  box29512_15_gram191_run0_eq

def box29512_15_gram191 : Tree 12 := .close 14 0x76b996b797b676849781968191836472874286426481428083408140
private theorem box29512_15_gram191_checked : box29512_15_gram191.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram191_run (by decide +kernel)

private def box29512_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram190_right.bind (run row29512Orientation.signs 28 0x876176b996b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647287428642978196816481428083408140))).map Grid.toRows)
private def box29512_15_gram192_run0 : Option (Grid 12) := box29512_15_gram192_run0Rows.map Grid.ofRows
private theorem box29512_15_gram192_run0_eq : (box29512_15_gram190_right.bind (run row29512Orientation.signs 28 0x876176b996b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647287428642978196816481428083408140)) = box29512_15_gram192_run0 := by decide +kernel

private theorem box29512_15_gram192_run : box29512_15_gram190_right.bind (run row29512Orientation.signs 28 0x876176b996b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647287428642978196816481428083408140) = box29512_15_gram192_run0 :=
  box29512_15_gram192_run0_eq

def box29512_15_gram192 : Tree 12 := .close 28 0x876176b996b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647287428642978196816481428083408140
private theorem box29512_15_gram192_checked : box29512_15_gram192.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram190_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram192_run (by decide +kernel)

def box29512_15_gram190 : Tree 12 := .split 17 0x61a5a68461846481648761a5a6847684648161a5a184718461849183874083408140 0 8 (193204016330137) box29512_15_gram191 box29512_15_gram192
private theorem box29512_15_gram190_checked : box29512_15_gram190.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram186_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram190_run box29512_15_gram190_left_eq box29512_15_gram190_right_eq box29512_15_gram191_checked box29512_15_gram192_checked

def box29512_15_gram186 : Tree 12 := .split 9 0xa187a7846472768187408742428081408130 4 8 (-80451446055557) box29512_15_gram187 box29512_15_gram190
private theorem box29512_15_gram186_checked : box29512_15_gram186.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram185_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram186_run box29512_15_gram186_left_eq box29512_15_gram186_right_eq box29512_15_gram187_checked box29512_15_gram190_checked

private def box29512_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram185_right.bind (run row29512Orientation.signs 10 0xa1746187a685a784874064828742428081408130))).map Grid.toRows)
private def box29512_15_gram193_run0 : Option (Grid 12) := box29512_15_gram193_run0Rows.map Grid.ofRows
private theorem box29512_15_gram193_run0_eq : (box29512_15_gram185_right.bind (run row29512Orientation.signs 10 0xa1746187a685a784874064828742428081408130)) = box29512_15_gram193_run0 := by decide +kernel

private theorem box29512_15_gram193_run : box29512_15_gram185_right.bind (run row29512Orientation.signs 10 0xa1746187a685a784874064828742428081408130) = box29512_15_gram193_run0 :=
  box29512_15_gram193_run0_eq

private def box29512_15_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram193_run0 0 0 4 8 (-80451446055557) false).map Grid.toRows)
private def box29512_15_gram193_left : Option (Grid 12) := box29512_15_gram193_leftRows.map Grid.ofRows
private theorem box29512_15_gram193_left_eq : splitChild? row29512Orientation.signs box29512_15_gram193_run0 0 0 4 8 (-80451446055557) false = box29512_15_gram193_left := by decide +kernel

private def box29512_15_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram193_run0 0 0 4 8 (-80451446055557) true).map Grid.toRows)
private def box29512_15_gram193_right : Option (Grid 12) := box29512_15_gram193_rightRows.map Grid.ofRows
private theorem box29512_15_gram193_right_eq : splitChild? row29512Orientation.signs box29512_15_gram193_run0 0 0 4 8 (-80451446055557) true = box29512_15_gram193_right := by decide +kernel

private def box29512_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram193_left.bind (run row29512Orientation.signs 7 0x618464877684648161a5a1848140))).map Grid.toRows)
private def box29512_15_gram194_run0 : Option (Grid 12) := box29512_15_gram194_run0Rows.map Grid.ofRows
private theorem box29512_15_gram194_run0_eq : (box29512_15_gram193_left.bind (run row29512Orientation.signs 7 0x618464877684648161a5a1848140)) = box29512_15_gram194_run0 := by decide +kernel

private theorem box29512_15_gram194_run : box29512_15_gram193_left.bind (run row29512Orientation.signs 7 0x618464877684648161a5a1848140) = box29512_15_gram194_run0 :=
  box29512_15_gram194_run0_eq

private def box29512_15_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram194_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram194_left : Option (Grid 12) := box29512_15_gram194_leftRows.map Grid.ofRows
private theorem box29512_15_gram194_left_eq : splitChild? row29512Orientation.signs box29512_15_gram194_run0 0 0 0 8 (204200577209671) false = box29512_15_gram194_left := by decide +kernel

private def box29512_15_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram194_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram194_right : Option (Grid 12) := box29512_15_gram194_rightRows.map Grid.ofRows
private theorem box29512_15_gram194_right_eq : splitChild? row29512Orientation.signs box29512_15_gram194_run0 0 0 0 8 (204200577209671) true = box29512_15_gram194_right := by decide +kernel

private def box29512_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram194_left.bind (run row29512Orientation.signs 32 0x976176b996b797b676847184647287919681648176b996b797b676846184647286429681648176b996b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a18471846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_15_gram195_run0 : Option (Grid 12) := box29512_15_gram195_run0Rows.map Grid.ofRows
private theorem box29512_15_gram195_run0_eq : (box29512_15_gram194_left.bind (run row29512Orientation.signs 32 0x976176b996b797b676847184647287919681648176b996b797b676846184647286429681648176b996b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a18471846184918364728742864264814280874083408140)) = box29512_15_gram195_run0 := by decide +kernel

private def box29512_15_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram195_run0.bind (run row29512Orientation.signs 18 0x976176b996b797b676847184647287919681648176b996b797b676846184647286429681))).map Grid.toRows)
private def box29512_15_gram195_run32 : Option (Grid 12) := box29512_15_gram195_run32Rows.map Grid.ofRows
private theorem box29512_15_gram195_run32_eq : (box29512_15_gram195_run0.bind (run row29512Orientation.signs 18 0x976176b996b797b676847184647287919681648176b996b797b676846184647286429681)) = box29512_15_gram195_run32 := by decide +kernel

private theorem box29512_15_gram195_run : box29512_15_gram194_left.bind (run row29512Orientation.signs 50 0x976176b996b797b676847184647287919681648176b996b797b676846184647286429681648176b996b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a18471846184918364728742864264814280874083408140) = box29512_15_gram195_run32 :=
  run_from_eq row29512Orientation.signs 32 18 0x976176b996b797b676847184647287919681648176b996b797b676846184647286429681648176b996b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a18471846184918364728742864264814280874083408140 box29512_15_gram195_run0_eq (box29512_15_gram195_run32_eq)

def box29512_15_gram195 : Tree 12 := .close 50 0x976176b996b797b676847184647287919681648176b996b797b676846184647286429681648176b996b797b661a57684864296816481a65196b761a576846184864297816481a65161a5a684a18471846184918364728742864264814280874083408140
private theorem box29512_15_gram195_checked : box29512_15_gram195.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram194_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram195_run (by decide +kernel)

private def box29512_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram194_right.bind (run row29512Orientation.signs 11 0x61a5a684a18471846184918387424280874083408140))).map Grid.toRows)
private def box29512_15_gram196_run0 : Option (Grid 12) := box29512_15_gram196_run0Rows.map Grid.ofRows
private theorem box29512_15_gram196_run0_eq : (box29512_15_gram194_right.bind (run row29512Orientation.signs 11 0x61a5a684a18471846184918387424280874083408140)) = box29512_15_gram196_run0 := by decide +kernel

private theorem box29512_15_gram196_run : box29512_15_gram194_right.bind (run row29512Orientation.signs 11 0x61a5a684a18471846184918387424280874083408140) = box29512_15_gram196_run0 :=
  box29512_15_gram196_run0_eq

private def box29512_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram196_run0 0 0 4 8 (-83261172394555) false).map Grid.toRows)
private def box29512_15_gram196_left : Option (Grid 12) := box29512_15_gram196_leftRows.map Grid.ofRows
private theorem box29512_15_gram196_left_eq : splitChild? row29512Orientation.signs box29512_15_gram196_run0 0 0 4 8 (-83261172394555) false = box29512_15_gram196_left := by decide +kernel

private def box29512_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram196_run0 0 0 4 8 (-83261172394555) true).map Grid.toRows)
private def box29512_15_gram196_right : Option (Grid 12) := box29512_15_gram196_rightRows.map Grid.ofRows
private theorem box29512_15_gram196_right_eq : splitChild? row29512Orientation.signs box29512_15_gram196_run0 0 0 4 8 (-83261172394555) true = box29512_15_gram196_right := by decide +kernel

private def box29512_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram196_left.bind (run row29512Orientation.signs 28 0x76b996b797b6968176b996b797b67684864297819681648196b761a57684a184718461849183647287428642978164814280874083408140))).map Grid.toRows)
private def box29512_15_gram197_run0 : Option (Grid 12) := box29512_15_gram197_run0Rows.map Grid.ofRows
private theorem box29512_15_gram197_run0_eq : (box29512_15_gram196_left.bind (run row29512Orientation.signs 28 0x76b996b797b6968176b996b797b67684864297819681648196b761a57684a184718461849183647287428642978164814280874083408140)) = box29512_15_gram197_run0 := by decide +kernel

private theorem box29512_15_gram197_run : box29512_15_gram196_left.bind (run row29512Orientation.signs 28 0x76b996b797b6968176b996b797b67684864297819681648196b761a57684a184718461849183647287428642978164814280874083408140) = box29512_15_gram197_run0 :=
  box29512_15_gram197_run0_eq

def box29512_15_gram197 : Tree 12 := .close 28 0x76b996b797b6968176b996b797b67684864297819681648196b761a57684a184718461849183647287428642978164814280874083408140
private theorem box29512_15_gram197_checked : box29512_15_gram197.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram196_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram197_run (by decide +kernel)

private def box29512_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram196_right.bind (run row29512Orientation.signs 29 0xa165a68461846472648176b996b797b67684864297819681648196b7648761a57684a18471846184918364728742864297816481428083408140))).map Grid.toRows)
private def box29512_15_gram198_run0 : Option (Grid 12) := box29512_15_gram198_run0Rows.map Grid.ofRows
private theorem box29512_15_gram198_run0_eq : (box29512_15_gram196_right.bind (run row29512Orientation.signs 29 0xa165a68461846472648176b996b797b67684864297819681648196b7648761a57684a18471846184918364728742864297816481428083408140)) = box29512_15_gram198_run0 := by decide +kernel

private theorem box29512_15_gram198_run : box29512_15_gram196_right.bind (run row29512Orientation.signs 29 0xa165a68461846472648176b996b797b67684864297819681648196b7648761a57684a18471846184918364728742864297816481428083408140) = box29512_15_gram198_run0 :=
  box29512_15_gram198_run0_eq

def box29512_15_gram198 : Tree 12 := .close 29 0xa165a68461846472648176b996b797b67684864297819681648196b7648761a57684a18471846184918364728742864297816481428083408140
private theorem box29512_15_gram198_checked : box29512_15_gram198.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram196_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram198_run (by decide +kernel)

def box29512_15_gram196 : Tree 12 := .split 11 0x61a5a684a18471846184918387424280874083408140 4 8 (-83261172394555) box29512_15_gram197 box29512_15_gram198
private theorem box29512_15_gram196_checked : box29512_15_gram196.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram194_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram196_run box29512_15_gram196_left_eq box29512_15_gram196_right_eq box29512_15_gram197_checked box29512_15_gram198_checked

def box29512_15_gram194 : Tree 12 := .split 7 0x618464877684648161a5a1848140 0 8 (204200577209671) box29512_15_gram195 box29512_15_gram196
private theorem box29512_15_gram194_checked : box29512_15_gram194.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram193_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram194_run box29512_15_gram194_left_eq box29512_15_gram194_right_eq box29512_15_gram195_checked box29512_15_gram196_checked

private def box29512_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram193_right.bind (run row29512Orientation.signs 5 0x61a5a184768187408140))).map Grid.toRows)
private def box29512_15_gram199_run0 : Option (Grid 12) := box29512_15_gram199_run0Rows.map Grid.ofRows
private theorem box29512_15_gram199_run0_eq : (box29512_15_gram193_right.bind (run row29512Orientation.signs 5 0x61a5a184768187408140)) = box29512_15_gram199_run0 := by decide +kernel

private theorem box29512_15_gram199_run : box29512_15_gram193_right.bind (run row29512Orientation.signs 5 0x61a5a184768187408140) = box29512_15_gram199_run0 :=
  box29512_15_gram199_run0_eq

private def box29512_15_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram199_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram199_left : Option (Grid 12) := box29512_15_gram199_leftRows.map Grid.ofRows
private theorem box29512_15_gram199_left_eq : splitChild? row29512Orientation.signs box29512_15_gram199_run0 0 0 0 8 (204200577209671) false = box29512_15_gram199_left := by decide +kernel

private def box29512_15_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram199_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram199_right : Option (Grid 12) := box29512_15_gram199_rightRows.map Grid.ofRows
private theorem box29512_15_gram199_right_eq : splitChild? row29512Orientation.signs box29512_15_gram199_run0 0 0 0 8 (204200577209671) true = box29512_15_gram199_right := by decide +kernel

private def box29512_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram199_left.bind (run row29512Orientation.signs 32 0x976176b996b797b676846184647276b996b797b6968196b797b661a576848642978196816481a65161a5a684a184718461849183647287426481428083408140))).map Grid.toRows)
private def box29512_15_gram200_run0 : Option (Grid 12) := box29512_15_gram200_run0Rows.map Grid.ofRows
private theorem box29512_15_gram200_run0_eq : (box29512_15_gram199_left.bind (run row29512Orientation.signs 32 0x976176b996b797b676846184647276b996b797b6968196b797b661a576848642978196816481a65161a5a684a184718461849183647287426481428083408140)) = box29512_15_gram200_run0 := by decide +kernel

private theorem box29512_15_gram200_run : box29512_15_gram199_left.bind (run row29512Orientation.signs 32 0x976176b996b797b676846184647276b996b797b6968196b797b661a576848642978196816481a65161a5a684a184718461849183647287426481428083408140) = box29512_15_gram200_run0 :=
  box29512_15_gram200_run0_eq

def box29512_15_gram200 : Tree 12 := .close 32 0x976176b996b797b676846184647276b996b797b6968196b797b661a576848642978196816481a65161a5a684a184718461849183647287426481428083408140
private theorem box29512_15_gram200_checked : box29512_15_gram200.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram199_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram200_run (by decide +kernel)

private def box29512_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram199_right.bind (run row29512Orientation.signs 16 0x96b77684618497816481648761a5a18471849183647287424280874083408140))).map Grid.toRows)
private def box29512_15_gram201_run0 : Option (Grid 12) := box29512_15_gram201_run0Rows.map Grid.ofRows
private theorem box29512_15_gram201_run0_eq : (box29512_15_gram199_right.bind (run row29512Orientation.signs 16 0x96b77684618497816481648761a5a18471849183647287424280874083408140)) = box29512_15_gram201_run0 := by decide +kernel

private theorem box29512_15_gram201_run : box29512_15_gram199_right.bind (run row29512Orientation.signs 16 0x96b77684618497816481648761a5a18471849183647287424280874083408140) = box29512_15_gram201_run0 :=
  box29512_15_gram201_run0_eq

private def box29512_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram201_run0 0 0 4 8 (-77641719716560) false).map Grid.toRows)
private def box29512_15_gram201_left : Option (Grid 12) := box29512_15_gram201_leftRows.map Grid.ofRows
private theorem box29512_15_gram201_left_eq : splitChild? row29512Orientation.signs box29512_15_gram201_run0 0 0 4 8 (-77641719716560) false = box29512_15_gram201_left := by decide +kernel

private def box29512_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram201_run0 0 0 4 8 (-77641719716560) true).map Grid.toRows)
private def box29512_15_gram201_right : Option (Grid 12) := box29512_15_gram201_rightRows.map Grid.ofRows
private theorem box29512_15_gram201_right_eq : splitChild? row29512Orientation.signs box29512_15_gram201_run0 0 0 4 8 (-77641719716560) true = box29512_15_gram201_right := by decide +kernel

private def box29512_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram201_left.bind (run row29512Orientation.signs 32 0x70646082647270626481867176b996b797b67684864297819681648196b7648761a57684a1847184618460849183647287428642978164814280874083408140))).map Grid.toRows)
private def box29512_15_gram202_run0 : Option (Grid 12) := box29512_15_gram202_run0Rows.map Grid.ofRows
private theorem box29512_15_gram202_run0_eq : (box29512_15_gram201_left.bind (run row29512Orientation.signs 32 0x70646082647270626481867176b996b797b67684864297819681648196b7648761a57684a1847184618460849183647287428642978164814280874083408140)) = box29512_15_gram202_run0 := by decide +kernel

private theorem box29512_15_gram202_run : box29512_15_gram201_left.bind (run row29512Orientation.signs 32 0x70646082647270626481867176b996b797b67684864297819681648196b7648761a57684a1847184618460849183647287428642978164814280874083408140) = box29512_15_gram202_run0 :=
  box29512_15_gram202_run0_eq

def box29512_15_gram202 : Tree 12 := .close 32 0x70646082647270626481867176b996b797b67684864297819681648196b7648761a57684a1847184618460849183647287428642978164814280874083408140
private theorem box29512_15_gram202_checked : box29512_15_gram202.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram201_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram202_run (by decide +kernel)

private def box29512_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram201_right.bind (run row29512Orientation.signs 27 0x867176b996b797b67684864297819681648196b7648797b661a57684a184718461849183647287428642978196816481428083408140))).map Grid.toRows)
private def box29512_15_gram203_run0 : Option (Grid 12) := box29512_15_gram203_run0Rows.map Grid.ofRows
private theorem box29512_15_gram203_run0_eq : (box29512_15_gram201_right.bind (run row29512Orientation.signs 27 0x867176b996b797b67684864297819681648196b7648797b661a57684a184718461849183647287428642978196816481428083408140)) = box29512_15_gram203_run0 := by decide +kernel

private theorem box29512_15_gram203_run : box29512_15_gram201_right.bind (run row29512Orientation.signs 27 0x867176b996b797b67684864297819681648196b7648797b661a57684a184718461849183647287428642978196816481428083408140) = box29512_15_gram203_run0 :=
  box29512_15_gram203_run0_eq

def box29512_15_gram203 : Tree 12 := .close 27 0x867176b996b797b67684864297819681648196b7648797b661a57684a184718461849183647287428642978196816481428083408140
private theorem box29512_15_gram203_checked : box29512_15_gram203.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram201_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram203_run (by decide +kernel)

def box29512_15_gram201 : Tree 12 := .split 16 0x96b77684618497816481648761a5a18471849183647287424280874083408140 4 8 (-77641719716560) box29512_15_gram202 box29512_15_gram203
private theorem box29512_15_gram201_checked : box29512_15_gram201.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram199_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram201_run box29512_15_gram201_left_eq box29512_15_gram201_right_eq box29512_15_gram202_checked box29512_15_gram203_checked

def box29512_15_gram199 : Tree 12 := .split 5 0x61a5a184768187408140 0 8 (204200577209671) box29512_15_gram200 box29512_15_gram201
private theorem box29512_15_gram199_checked : box29512_15_gram199.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram193_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram199_run box29512_15_gram199_left_eq box29512_15_gram199_right_eq box29512_15_gram200_checked box29512_15_gram201_checked

def box29512_15_gram193 : Tree 12 := .split 10 0xa1746187a685a784874064828742428081408130 4 8 (-80451446055557) box29512_15_gram194 box29512_15_gram199
private theorem box29512_15_gram193_checked : box29512_15_gram193.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram185_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram193_run box29512_15_gram193_left_eq box29512_15_gram193_right_eq box29512_15_gram194_checked box29512_15_gram199_checked

def box29512_15_gram185 : Tree 12 := .split 0 0x0 0 8 (198702296769904) box29512_15_gram186 box29512_15_gram193
theorem box29512_15_gram185_checked : box29512_15_gram185.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram185_run box29512_15_gram185_left_eq box29512_15_gram185_right_eq box29512_15_gram186_checked box29512_15_gram193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
