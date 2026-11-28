module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram602_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_16_gram644_run0 : Option (Grid 12) := box12112_16_gram644_run0Rows.map Grid.ofRows
private theorem box12112_16_gram644_run0_eq : (box12112_16_gram602_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_16_gram644_run0 := by decide +kernel

private theorem box12112_16_gram644_run : box12112_16_gram602_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_16_gram644_run0 :=
  box12112_16_gram644_run0_eq

private def box12112_16_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram644_run0 0 0 2 8 (-68405297885430) false).map Grid.toRows)
private def box12112_16_gram644_left : Option (Grid 12) := box12112_16_gram644_leftRows.map Grid.ofRows
private theorem box12112_16_gram644_left_eq : splitChild? row12112Orientation.signs box12112_16_gram644_run0 0 0 2 8 (-68405297885430) false = box12112_16_gram644_left := by decide +kernel

private def box12112_16_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram644_run0 0 0 2 8 (-68405297885430) true).map Grid.toRows)
private def box12112_16_gram644_right : Option (Grid 12) := box12112_16_gram644_rightRows.map Grid.ofRows
private theorem box12112_16_gram644_right_eq : splitChild? row12112Orientation.signs box12112_16_gram644_run0 0 0 2 8 (-68405297885430) true = box12112_16_gram644_right := by decide +kernel

private def box12112_16_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram644_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_16_gram645_run0 : Option (Grid 12) := box12112_16_gram645_run0Rows.map Grid.ofRows
private theorem box12112_16_gram645_run0_eq : (box12112_16_gram644_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_16_gram645_run0 := by decide +kernel

private theorem box12112_16_gram645_run : box12112_16_gram644_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_16_gram645_run0 :=
  box12112_16_gram645_run0_eq

private def box12112_16_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram645_run0 0 0 2 3 (54754719359676) false).map Grid.toRows)
private def box12112_16_gram645_left : Option (Grid 12) := box12112_16_gram645_leftRows.map Grid.ofRows
private theorem box12112_16_gram645_left_eq : splitChild? row12112Orientation.signs box12112_16_gram645_run0 0 0 2 3 (54754719359676) false = box12112_16_gram645_left := by decide +kernel

private def box12112_16_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram645_run0 0 0 2 3 (54754719359676) true).map Grid.toRows)
private def box12112_16_gram645_right : Option (Grid 12) := box12112_16_gram645_rightRows.map Grid.ofRows
private theorem box12112_16_gram645_right_eq : splitChild? row12112Orientation.signs box12112_16_gram645_run0 0 0 2 3 (54754719359676) true = box12112_16_gram645_right := by decide +kernel

private def box12112_16_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram645_left.bind (run row12112Orientation.signs 28 0xb273b263b372b36272307083b2637263b372806286327032826576837283b263726386327285826575638632826576838652863265326032))).map Grid.toRows)
private def box12112_16_gram646_run0 : Option (Grid 12) := box12112_16_gram646_run0Rows.map Grid.ofRows
private theorem box12112_16_gram646_run0_eq : (box12112_16_gram645_left.bind (run row12112Orientation.signs 28 0xb273b263b372b36272307083b2637263b372806286327032826576837283b263726386327285826575638632826576838652863265326032)) = box12112_16_gram646_run0 := by decide +kernel

private theorem box12112_16_gram646_run : box12112_16_gram645_left.bind (run row12112Orientation.signs 28 0xb273b263b372b36272307083b2637263b372806286327032826576837283b263726386327285826575638632826576838652863265326032) = box12112_16_gram646_run0 :=
  box12112_16_gram646_run0_eq

def box12112_16_gram646 : Tree 12 := .close 28 0xb273b263b372b36272307083b2637263b372806286327032826576837283b263726386327285826575638632826576838652863265326032
private theorem box12112_16_gram646_checked : box12112_16_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram645_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram646_run (by decide +kernel)

private def box12112_16_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram645_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_16_gram647_run0 : Option (Grid 12) := box12112_16_gram647_run0Rows.map Grid.ofRows
private theorem box12112_16_gram647_run0_eq : (box12112_16_gram645_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_16_gram647_run0 := by decide +kernel

private theorem box12112_16_gram647_run : box12112_16_gram645_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_16_gram647_run0 :=
  box12112_16_gram647_run0_eq

private def box12112_16_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram647_run0 0 0 3 6 (87553456830974) false).map Grid.toRows)
private def box12112_16_gram647_left : Option (Grid 12) := box12112_16_gram647_leftRows.map Grid.ofRows
private theorem box12112_16_gram647_left_eq : splitChild? row12112Orientation.signs box12112_16_gram647_run0 0 0 3 6 (87553456830974) false = box12112_16_gram647_left := by decide +kernel

private def box12112_16_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram647_run0 0 0 3 6 (87553456830974) true).map Grid.toRows)
private def box12112_16_gram647_right : Option (Grid 12) := box12112_16_gram647_rightRows.map Grid.ofRows
private theorem box12112_16_gram647_right_eq : splitChild? row12112Orientation.signs box12112_16_gram647_run0 0 0 3 6 (87553456830974) true = box12112_16_gram647_right := by decide +kernel

private def box12112_16_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram647_left.bind (run row12112Orientation.signs 6 0x726351207683506365326032))).map Grid.toRows)
private def box12112_16_gram648_run0 : Option (Grid 12) := box12112_16_gram648_run0Rows.map Grid.ofRows
private theorem box12112_16_gram648_run0_eq : (box12112_16_gram647_left.bind (run row12112Orientation.signs 6 0x726351207683506365326032)) = box12112_16_gram648_run0 := by decide +kernel

private theorem box12112_16_gram648_run : box12112_16_gram647_left.bind (run row12112Orientation.signs 6 0x726351207683506365326032) = box12112_16_gram648_run0 :=
  box12112_16_gram648_run0_eq

private def box12112_16_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram648_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram648_left : Option (Grid 12) := box12112_16_gram648_leftRows.map Grid.ofRows
private theorem box12112_16_gram648_left_eq : splitChild? row12112Orientation.signs box12112_16_gram648_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram648_left := by decide +kernel

private def box12112_16_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram648_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram648_right : Option (Grid 12) := box12112_16_gram648_rightRows.map Grid.ofRows
private theorem box12112_16_gram648_right_eq : splitChild? row12112Orientation.signs box12112_16_gram648_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram648_right := by decide +kernel

private def box12112_16_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram648_left.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_16_gram649_run0 : Option (Grid 12) := box12112_16_gram649_run0Rows.map Grid.ofRows
private theorem box12112_16_gram649_run0_eq : (box12112_16_gram648_left.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_16_gram649_run0 := by decide +kernel

private theorem box12112_16_gram649_run : box12112_16_gram648_left.bind (run row12112Orientation.signs 2 0x91727285) = box12112_16_gram649_run0 :=
  box12112_16_gram649_run0_eq

private def box12112_16_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram649_run0 0 0 2 3 (71016561840468) false).map Grid.toRows)
private def box12112_16_gram649_left : Option (Grid 12) := box12112_16_gram649_leftRows.map Grid.ofRows
private theorem box12112_16_gram649_left_eq : splitChild? row12112Orientation.signs box12112_16_gram649_run0 0 0 2 3 (71016561840468) false = box12112_16_gram649_left := by decide +kernel

private def box12112_16_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram649_run0 0 0 2 3 (71016561840468) true).map Grid.toRows)
private def box12112_16_gram649_right : Option (Grid 12) := box12112_16_gram649_rightRows.map Grid.ofRows
private theorem box12112_16_gram649_right_eq : splitChild? row12112Orientation.signs box12112_16_gram649_run0 0 0 2 3 (71016561840468) true = box12112_16_gram649_right := by decide +kernel

private def box12112_16_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram649_left.bind (run row12112Orientation.signs 6 0x865286326532638286526532))).map Grid.toRows)
private def box12112_16_gram650_run0 : Option (Grid 12) := box12112_16_gram650_run0Rows.map Grid.ofRows
private theorem box12112_16_gram650_run0_eq : (box12112_16_gram649_left.bind (run row12112Orientation.signs 6 0x865286326532638286526532)) = box12112_16_gram650_run0 := by decide +kernel

private theorem box12112_16_gram650_run : box12112_16_gram649_left.bind (run row12112Orientation.signs 6 0x865286326532638286526532) = box12112_16_gram650_run0 :=
  box12112_16_gram650_run0_eq

def box12112_16_gram650 : Tree 12 := .close 6 0x865286326532638286526532
private theorem box12112_16_gram650_checked : box12112_16_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram650_run (by decide +kernel)

private def box12112_16_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram649_right.bind (run row12112Orientation.signs 11 0x42109271728575637263b16291626132513292712130))).map Grid.toRows)
private def box12112_16_gram651_run0 : Option (Grid 12) := box12112_16_gram651_run0Rows.map Grid.ofRows
private theorem box12112_16_gram651_run0_eq : (box12112_16_gram649_right.bind (run row12112Orientation.signs 11 0x42109271728575637263b16291626132513292712130)) = box12112_16_gram651_run0 := by decide +kernel

private theorem box12112_16_gram651_run : box12112_16_gram649_right.bind (run row12112Orientation.signs 11 0x42109271728575637263b16291626132513292712130) = box12112_16_gram651_run0 :=
  box12112_16_gram651_run0_eq

private def box12112_16_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram651_run0 0 0 3 6 (75615993679327) false).map Grid.toRows)
private def box12112_16_gram651_left : Option (Grid 12) := box12112_16_gram651_leftRows.map Grid.ofRows
private theorem box12112_16_gram651_left_eq : splitChild? row12112Orientation.signs box12112_16_gram651_run0 0 0 3 6 (75615993679327) false = box12112_16_gram651_left := by decide +kernel

private def box12112_16_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram651_run0 0 0 3 6 (75615993679327) true).map Grid.toRows)
private def box12112_16_gram651_right : Option (Grid 12) := box12112_16_gram651_rightRows.map Grid.ofRows
private theorem box12112_16_gram651_right_eq : splitChild? row12112Orientation.signs box12112_16_gram651_run0 0 0 3 6 (75615993679327) true = box12112_16_gram651_right := by decide +kernel

private def box12112_16_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram651_left.bind (run row12112Orientation.signs 14 0xb263b3724210b2634031728575637263439176839362916265326132))).map Grid.toRows)
private def box12112_16_gram652_run0 : Option (Grid 12) := box12112_16_gram652_run0Rows.map Grid.ofRows
private theorem box12112_16_gram652_run0_eq : (box12112_16_gram651_left.bind (run row12112Orientation.signs 14 0xb263b3724210b2634031728575637263439176839362916265326132)) = box12112_16_gram652_run0 := by decide +kernel

private theorem box12112_16_gram652_run : box12112_16_gram651_left.bind (run row12112Orientation.signs 14 0xb263b3724210b2634031728575637263439176839362916265326132) = box12112_16_gram652_run0 :=
  box12112_16_gram652_run0_eq

private def box12112_16_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram652_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram652_left : Option (Grid 12) := box12112_16_gram652_leftRows.map Grid.ofRows
private theorem box12112_16_gram652_left_eq : splitChild? row12112Orientation.signs box12112_16_gram652_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram652_left := by decide +kernel

private def box12112_16_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram652_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram652_right : Option (Grid 12) := box12112_16_gram652_rightRows.map Grid.ofRows
private theorem box12112_16_gram652_right_eq : splitChild? row12112Orientation.signs box12112_16_gram652_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram652_right := by decide +kernel

private def box12112_16_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram652_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3727285b263b3728152))).map Grid.toRows)
private def box12112_16_gram653_run0 : Option (Grid 12) := box12112_16_gram653_run0Rows.map Grid.ofRows
private theorem box12112_16_gram653_run0_eq : (box12112_16_gram652_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3727285b263b3728152)) = box12112_16_gram653_run0 := by decide +kernel

private theorem box12112_16_gram653_run : box12112_16_gram652_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3727285b263b3728152) = box12112_16_gram653_run0 :=
  box12112_16_gram653_run0_eq

private def box12112_16_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram653_run0 0 0 2 3 (79147483080864) false).map Grid.toRows)
private def box12112_16_gram653_left : Option (Grid 12) := box12112_16_gram653_leftRows.map Grid.ofRows
private theorem box12112_16_gram653_left_eq : splitChild? row12112Orientation.signs box12112_16_gram653_run0 0 0 2 3 (79147483080864) false = box12112_16_gram653_left := by decide +kernel

private def box12112_16_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram653_run0 0 0 2 3 (79147483080864) true).map Grid.toRows)
private def box12112_16_gram653_right : Option (Grid 12) := box12112_16_gram653_rightRows.map Grid.ofRows
private theorem box12112_16_gram653_right_eq : splitChild? row12112Orientation.signs box12112_16_gram653_run0 0 0 2 3 (79147483080864) true = box12112_16_gram653_right := by decide +kernel

private def box12112_16_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram653_left.bind (run row12112Orientation.signs 16 0x71b6b1a5a19476837183b563816353825182b37286526532b132813261322130))).map Grid.toRows)
private def box12112_16_gram654_run0 : Option (Grid 12) := box12112_16_gram654_run0Rows.map Grid.ofRows
private theorem box12112_16_gram654_run0_eq : (box12112_16_gram653_left.bind (run row12112Orientation.signs 16 0x71b6b1a5a19476837183b563816353825182b37286526532b132813261322130)) = box12112_16_gram654_run0 := by decide +kernel

private theorem box12112_16_gram654_run : box12112_16_gram653_left.bind (run row12112Orientation.signs 16 0x71b6b1a5a19476837183b563816353825182b37286526532b132813261322130) = box12112_16_gram654_run0 :=
  box12112_16_gram654_run0_eq

def box12112_16_gram654 : Tree 12 := .close 16 0x71b6b1a5a19476837183b563816353825182b37286526532b132813261322130
private theorem box12112_16_gram654_checked : box12112_16_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram653_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram654_run (by decide +kernel)

private def box12112_16_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram653_right.bind (run row12112Orientation.signs 14 0x603163216194645154bab563b3726532b43261325132603243212130))).map Grid.toRows)
private def box12112_16_gram655_run0 : Option (Grid 12) := box12112_16_gram655_run0Rows.map Grid.ofRows
private theorem box12112_16_gram655_run0_eq : (box12112_16_gram653_right.bind (run row12112Orientation.signs 14 0x603163216194645154bab563b3726532b43261325132603243212130)) = box12112_16_gram655_run0 := by decide +kernel

private theorem box12112_16_gram655_run : box12112_16_gram653_right.bind (run row12112Orientation.signs 14 0x603163216194645154bab563b3726532b43261325132603243212130) = box12112_16_gram655_run0 :=
  box12112_16_gram655_run0_eq

def box12112_16_gram655 : Tree 12 := .close 14 0x603163216194645154bab563b3726532b43261325132603243212130
private theorem box12112_16_gram655_checked : box12112_16_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram653_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram655_run (by decide +kernel)

def box12112_16_gram653 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b3727285b263b3728152 2 3 (79147483080864) box12112_16_gram654 box12112_16_gram655
private theorem box12112_16_gram653_checked : box12112_16_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram652_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram653_run box12112_16_gram653_left_eq box12112_16_gram653_right_eq box12112_16_gram654_checked box12112_16_gram655_checked

private def box12112_16_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram652_right.bind (run row12112Orientation.signs 25 0xb194b983b963b863b453b372b17293628632b432713292714321549642857283b563b26372639582658263825382b3728652))).map Grid.toRows)
private def box12112_16_gram656_run0 : Option (Grid 12) := box12112_16_gram656_run0Rows.map Grid.ofRows
private theorem box12112_16_gram656_run0_eq : (box12112_16_gram652_right.bind (run row12112Orientation.signs 25 0xb194b983b963b863b453b372b17293628632b432713292714321549642857283b563b26372639582658263825382b3728652)) = box12112_16_gram656_run0 := by decide +kernel

private theorem box12112_16_gram656_run : box12112_16_gram652_right.bind (run row12112Orientation.signs 25 0xb194b983b963b863b453b372b17293628632b432713292714321549642857283b563b26372639582658263825382b3728652) = box12112_16_gram656_run0 :=
  box12112_16_gram656_run0_eq

def box12112_16_gram656 : Tree 12 := .close 25 0xb194b983b963b863b453b372b17293628632b432713292714321549642857283b563b26372639582658263825382b3728652
private theorem box12112_16_gram656_checked : box12112_16_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram652_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram656_run (by decide +kernel)

def box12112_16_gram652 : Tree 12 := .split 14 0xb263b3724210b2634031728575637263439176839362916265326132 2 8 (-103035995500933) box12112_16_gram653 box12112_16_gram656
private theorem box12112_16_gram652_checked : box12112_16_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram651_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram652_run box12112_16_gram652_left_eq box12112_16_gram652_right_eq box12112_16_gram653_checked box12112_16_gram656_checked

private def box12112_16_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram651_right.bind (run row12112Orientation.signs 32 0xb172b142b4324251b241b4214321423054ba4296b1a4b172b4324031432164304296b563b263b372432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032))).map Grid.toRows)
private def box12112_16_gram657_run0 : Option (Grid 12) := box12112_16_gram657_run0Rows.map Grid.ofRows
private theorem box12112_16_gram657_run0_eq : (box12112_16_gram651_right.bind (run row12112Orientation.signs 32 0xb172b142b4324251b241b4214321423054ba4296b1a4b172b4324031432164304296b563b263b372432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032)) = box12112_16_gram657_run0 := by decide +kernel

private def box12112_16_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram657_run0.bind (run row12112Orientation.signs 12 0xb172b142b4324251b241b4214321423054ba4296b1a4b172))).map Grid.toRows)
private def box12112_16_gram657_run32 : Option (Grid 12) := box12112_16_gram657_run32Rows.map Grid.ofRows
private theorem box12112_16_gram657_run32_eq : (box12112_16_gram657_run0.bind (run row12112Orientation.signs 12 0xb172b142b4324251b241b4214321423054ba4296b1a4b172)) = box12112_16_gram657_run32 := by decide +kernel

private theorem box12112_16_gram657_run : box12112_16_gram651_right.bind (run row12112Orientation.signs 44 0xb172b142b4324251b241b4214321423054ba4296b1a4b172b4324031432164304296b563b263b372432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032) = box12112_16_gram657_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb172b142b4324251b241b4214321423054ba4296b1a4b172b4324031432164304296b563b263b372432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032 box12112_16_gram657_run0_eq (box12112_16_gram657_run32_eq)

def box12112_16_gram657 : Tree 12 := .close 44 0xb172b142b4324251b241b4214321423054ba4296b1a4b172b4324031432164304296b563b263b372432164304210b263b3724031432172857563b2637263b37243917285a19476837563b263726393629162653261326032
private theorem box12112_16_gram657_checked : box12112_16_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram651_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram657_run (by decide +kernel)

def box12112_16_gram651 : Tree 12 := .split 11 0x42109271728575637263b16291626132513292712130 3 6 (75615993679327) box12112_16_gram652 box12112_16_gram657
private theorem box12112_16_gram651_checked : box12112_16_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram649_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram651_run box12112_16_gram651_left_eq box12112_16_gram651_right_eq box12112_16_gram652_checked box12112_16_gram657_checked

def box12112_16_gram649 : Tree 12 := .split 2 0x91727285 2 3 (71016561840468) box12112_16_gram650 box12112_16_gram651
private theorem box12112_16_gram649_checked : box12112_16_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram648_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram649_run box12112_16_gram649_left_eq box12112_16_gram649_right_eq box12112_16_gram650_checked box12112_16_gram651_checked

private def box12112_16_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram648_right.bind (run row12112Orientation.signs 3 0x836286528632))).map Grid.toRows)
private def box12112_16_gram658_run0 : Option (Grid 12) := box12112_16_gram658_run0Rows.map Grid.ofRows
private theorem box12112_16_gram658_run0_eq : (box12112_16_gram648_right.bind (run row12112Orientation.signs 3 0x836286528632)) = box12112_16_gram658_run0 := by decide +kernel

private theorem box12112_16_gram658_run : box12112_16_gram648_right.bind (run row12112Orientation.signs 3 0x836286528632) = box12112_16_gram658_run0 :=
  box12112_16_gram658_run0_eq

def box12112_16_gram658 : Tree 12 := .close 3 0x836286528632
private theorem box12112_16_gram658_checked : box12112_16_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram648_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram658_run (by decide +kernel)

def box12112_16_gram648 : Tree 12 := .split 6 0x726351207683506365326032 2 8 (-91492429629099) box12112_16_gram649 box12112_16_gram658
private theorem box12112_16_gram648_checked : box12112_16_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram647_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram648_run box12112_16_gram648_left_eq box12112_16_gram648_right_eq box12112_16_gram649_checked box12112_16_gram658_checked

private def box12112_16_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram647_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032))).map Grid.toRows)
private def box12112_16_gram659_run0 : Option (Grid 12) := box12112_16_gram659_run0Rows.map Grid.ofRows
private theorem box12112_16_gram659_run0_eq : (box12112_16_gram647_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032)) = box12112_16_gram659_run0 := by decide +kernel

private theorem box12112_16_gram659_run : box12112_16_gram647_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032) = box12112_16_gram659_run0 :=
  box12112_16_gram659_run0_eq

private def box12112_16_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram659_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram659_left : Option (Grid 12) := box12112_16_gram659_leftRows.map Grid.ofRows
private theorem box12112_16_gram659_left_eq : splitChild? row12112Orientation.signs box12112_16_gram659_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram659_left := by decide +kernel

private def box12112_16_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram659_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram659_right : Option (Grid 12) := box12112_16_gram659_rightRows.map Grid.ofRows
private theorem box12112_16_gram659_right_eq : splitChild? row12112Orientation.signs box12112_16_gram659_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram659_right := by decide +kernel

private theorem box12112_16_gram660_run : box12112_16_gram659_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram659_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram659_left

private def box12112_16_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram659_left 0 0 2 3 (71016561840468) false).map Grid.toRows)
private def box12112_16_gram660_left : Option (Grid 12) := box12112_16_gram660_leftRows.map Grid.ofRows
private theorem box12112_16_gram660_left_eq : splitChild? row12112Orientation.signs box12112_16_gram659_left 0 0 2 3 (71016561840468) false = box12112_16_gram660_left := by decide +kernel

private def box12112_16_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram659_left 0 0 2 3 (71016561840468) true).map Grid.toRows)
private def box12112_16_gram660_right : Option (Grid 12) := box12112_16_gram660_rightRows.map Grid.ofRows
private theorem box12112_16_gram660_right_eq : splitChild? row12112Orientation.signs box12112_16_gram659_left 0 0 2 3 (71016561840468) true = box12112_16_gram660_right := by decide +kernel

private def box12112_16_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram660_left.bind (run row12112Orientation.signs 9 0x108381628062865281528632653251326032))).map Grid.toRows)
private def box12112_16_gram661_run0 : Option (Grid 12) := box12112_16_gram661_run0Rows.map Grid.ofRows
private theorem box12112_16_gram661_run0_eq : (box12112_16_gram660_left.bind (run row12112Orientation.signs 9 0x108381628062865281528632653251326032)) = box12112_16_gram661_run0 := by decide +kernel

private theorem box12112_16_gram661_run : box12112_16_gram660_left.bind (run row12112Orientation.signs 9 0x108381628062865281528632653251326032) = box12112_16_gram661_run0 :=
  box12112_16_gram661_run0_eq

def box12112_16_gram661 : Tree 12 := .close 9 0x108381628062865281528632653251326032
private theorem box12112_16_gram661_checked : box12112_16_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram660_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram661_run (by decide +kernel)

private def box12112_16_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram660_right.bind (run row12112Orientation.signs 22 0x4210b263b3724031b263b37243917285b263b37293629271752172857563b263726391626132513292712130))).map Grid.toRows)
private def box12112_16_gram662_run0 : Option (Grid 12) := box12112_16_gram662_run0Rows.map Grid.ofRows
private theorem box12112_16_gram662_run0_eq : (box12112_16_gram660_right.bind (run row12112Orientation.signs 22 0x4210b263b3724031b263b37243917285b263b37293629271752172857563b263726391626132513292712130)) = box12112_16_gram662_run0 := by decide +kernel

private theorem box12112_16_gram662_run : box12112_16_gram660_right.bind (run row12112Orientation.signs 22 0x4210b263b3724031b263b37243917285b263b37293629271752172857563b263726391626132513292712130) = box12112_16_gram662_run0 :=
  box12112_16_gram662_run0_eq

private def box12112_16_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram662_run0 0 0 3 6 (99490919982621) false).map Grid.toRows)
private def box12112_16_gram662_left : Option (Grid 12) := box12112_16_gram662_leftRows.map Grid.ofRows
private theorem box12112_16_gram662_left_eq : splitChild? row12112Orientation.signs box12112_16_gram662_run0 0 0 3 6 (99490919982621) false = box12112_16_gram662_left := by decide +kernel

private def box12112_16_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram662_run0 0 0 3 6 (99490919982621) true).map Grid.toRows)
private def box12112_16_gram662_right : Option (Grid 12) := box12112_16_gram662_rightRows.map Grid.ofRows
private theorem box12112_16_gram662_right_eq : splitChild? row12112Orientation.signs box12112_16_gram662_run0 0 0 3 6 (99490919982621) true = box12112_16_gram662_right := by decide +kernel

private def box12112_16_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram662_left.bind (run row12112Orientation.signs 26 0xb241b4214296b453b37264514351425154bab432b1324321b563b263b372b172b3624391b2637263b372b3629362916265326132))).map Grid.toRows)
private def box12112_16_gram663_run0 : Option (Grid 12) := box12112_16_gram663_run0Rows.map Grid.ofRows
private theorem box12112_16_gram663_run0_eq : (box12112_16_gram662_left.bind (run row12112Orientation.signs 26 0xb241b4214296b453b37264514351425154bab432b1324321b563b263b372b172b3624391b2637263b372b3629362916265326132)) = box12112_16_gram663_run0 := by decide +kernel

private theorem box12112_16_gram663_run : box12112_16_gram662_left.bind (run row12112Orientation.signs 26 0xb241b4214296b453b37264514351425154bab432b1324321b563b263b372b172b3624391b2637263b372b3629362916265326132) = box12112_16_gram663_run0 :=
  box12112_16_gram663_run0_eq

def box12112_16_gram663 : Tree 12 := .close 26 0xb241b4214296b453b37264514351425154bab432b1324321b563b263b372b172b3624391b2637263b372b3629362916265326132
private theorem box12112_16_gram663_checked : box12112_16_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram662_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram663_run (by decide +kernel)

private def box12112_16_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram662_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b372b3624391a25172857563b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_16_gram664_run0 : Option (Grid 12) := box12112_16_gram664_run0Rows.map Grid.ofRows
private theorem box12112_16_gram664_run0_eq : (box12112_16_gram662_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b372b3624391a25172857563b2637263b372b362916265326132)) = box12112_16_gram664_run0 := by decide +kernel

private theorem box12112_16_gram664_run : box12112_16_gram662_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b372b3624391a25172857563b2637263b372b362916265326132) = box12112_16_gram664_run0 :=
  box12112_16_gram664_run0_eq

def box12112_16_gram664 : Tree 12 := .close 27 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b372b3624391a25172857563b2637263b372b362916265326132
private theorem box12112_16_gram664_checked : box12112_16_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram662_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram664_run (by decide +kernel)

def box12112_16_gram662 : Tree 12 := .split 22 0x4210b263b3724031b263b37243917285b263b37293629271752172857563b263726391626132513292712130 3 6 (99490919982621) box12112_16_gram663 box12112_16_gram664
private theorem box12112_16_gram662_checked : box12112_16_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram660_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram662_run box12112_16_gram662_left_eq box12112_16_gram662_right_eq box12112_16_gram663_checked box12112_16_gram664_checked

def box12112_16_gram660 : Tree 12 := .split 0 0x0 2 3 (71016561840468) box12112_16_gram661 box12112_16_gram662
private theorem box12112_16_gram660_checked : box12112_16_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram659_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram660_run box12112_16_gram660_left_eq box12112_16_gram660_right_eq box12112_16_gram661_checked box12112_16_gram662_checked

private def box12112_16_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram659_right.bind (run row12112Orientation.signs 3 0x218381628632))).map Grid.toRows)
private def box12112_16_gram665_run0 : Option (Grid 12) := box12112_16_gram665_run0Rows.map Grid.ofRows
private theorem box12112_16_gram665_run0_eq : (box12112_16_gram659_right.bind (run row12112Orientation.signs 3 0x218381628632)) = box12112_16_gram665_run0 := by decide +kernel

private theorem box12112_16_gram665_run : box12112_16_gram659_right.bind (run row12112Orientation.signs 3 0x218381628632) = box12112_16_gram665_run0 :=
  box12112_16_gram665_run0_eq

def box12112_16_gram665 : Tree 12 := .close 3 0x218381628632
private theorem box12112_16_gram665_checked : box12112_16_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram659_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram665_run (by decide +kernel)

def box12112_16_gram659 : Tree 12 := .split 10 0xb120512076837263b06350638652653261326032 2 8 (-91492429629099) box12112_16_gram660 box12112_16_gram665
private theorem box12112_16_gram659_checked : box12112_16_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram647_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram659_run box12112_16_gram659_left_eq box12112_16_gram659_right_eq box12112_16_gram660_checked box12112_16_gram665_checked

def box12112_16_gram647 : Tree 12 := .split 1 0x2130 3 6 (87553456830974) box12112_16_gram648 box12112_16_gram659
private theorem box12112_16_gram647_checked : box12112_16_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram645_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram647_run box12112_16_gram647_left_eq box12112_16_gram647_right_eq box12112_16_gram648_checked box12112_16_gram659_checked

def box12112_16_gram645 : Tree 12 := .split 1 0x6582 2 3 (54754719359676) box12112_16_gram646 box12112_16_gram647
private theorem box12112_16_gram645_checked : box12112_16_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram644_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram645_run box12112_16_gram645_left_eq box12112_16_gram645_right_eq box12112_16_gram646_checked box12112_16_gram647_checked

private def box12112_16_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram644_right.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_16_gram666_run0 : Option (Grid 12) := box12112_16_gram666_run0Rows.map Grid.ofRows
private theorem box12112_16_gram666_run0_eq : (box12112_16_gram644_right.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_16_gram666_run0 := by decide +kernel

private theorem box12112_16_gram666_run : box12112_16_gram644_right.bind (run row12112Orientation.signs 2 0x72856582) = box12112_16_gram666_run0 :=
  box12112_16_gram666_run0_eq

private def box12112_16_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram666_run0 0 0 2 3 (54754719359676) false).map Grid.toRows)
private def box12112_16_gram666_left : Option (Grid 12) := box12112_16_gram666_leftRows.map Grid.ofRows
private theorem box12112_16_gram666_left_eq : splitChild? row12112Orientation.signs box12112_16_gram666_run0 0 0 2 3 (54754719359676) false = box12112_16_gram666_left := by decide +kernel

private def box12112_16_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram666_run0 0 0 2 3 (54754719359676) true).map Grid.toRows)
private def box12112_16_gram666_right : Option (Grid 12) := box12112_16_gram666_rightRows.map Grid.ofRows
private theorem box12112_16_gram666_right_eq : splitChild? row12112Orientation.signs box12112_16_gram666_run0 0 0 2 3 (54754719359676) true = box12112_16_gram666_right := by decide +kernel

private def box12112_16_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram666_left.bind (run row12112Orientation.signs 12 0x728572838273726376826352862072636582635286326032))).map Grid.toRows)
private def box12112_16_gram667_run0 : Option (Grid 12) := box12112_16_gram667_run0Rows.map Grid.ofRows
private theorem box12112_16_gram667_run0_eq : (box12112_16_gram666_left.bind (run row12112Orientation.signs 12 0x728572838273726376826352862072636582635286326032)) = box12112_16_gram667_run0 := by decide +kernel

private theorem box12112_16_gram667_run : box12112_16_gram666_left.bind (run row12112Orientation.signs 12 0x728572838273726376826352862072636582635286326032) = box12112_16_gram667_run0 :=
  box12112_16_gram667_run0_eq

def box12112_16_gram667 : Tree 12 := .close 12 0x728572838273726376826352862072636582635286326032
private theorem box12112_16_gram667_checked : box12112_16_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram666_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram667_run (by decide +kernel)

private def box12112_16_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram666_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_16_gram668_run0 : Option (Grid 12) := box12112_16_gram668_run0Rows.map Grid.ofRows
private theorem box12112_16_gram668_run0_eq : (box12112_16_gram666_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_16_gram668_run0 := by decide +kernel

private theorem box12112_16_gram668_run : box12112_16_gram666_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_16_gram668_run0 :=
  box12112_16_gram668_run0_eq

def box12112_16_gram668 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_16_gram668_checked : box12112_16_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram666_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram668_run (by decide +kernel)

def box12112_16_gram666 : Tree 12 := .split 2 0x72856582 2 3 (54754719359676) box12112_16_gram667 box12112_16_gram668
private theorem box12112_16_gram666_checked : box12112_16_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram644_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram666_run box12112_16_gram666_left_eq box12112_16_gram666_right_eq box12112_16_gram667_checked box12112_16_gram668_checked

def box12112_16_gram644 : Tree 12 := .split 2 0x61308673 2 8 (-68405297885430) box12112_16_gram645 box12112_16_gram666
theorem box12112_16_gram644_checked : box12112_16_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram602_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram644_run box12112_16_gram644_left_eq box12112_16_gram644_right_eq box12112_16_gram645_checked box12112_16_gram666_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
