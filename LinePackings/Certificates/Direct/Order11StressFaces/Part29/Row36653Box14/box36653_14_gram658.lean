module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram632_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram658_run0 : Option (Grid 11) := box36653_14_gram658_run0Rows.map Grid.ofRows
private theorem box36653_14_gram658_run0_eq : (box36653_14_gram632_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram658_run0 := by decide +kernel

private theorem box36653_14_gram658_run : box36653_14_gram632_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram658_run0 :=
  box36653_14_gram658_run0_eq

private def box36653_14_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram658_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram658_left : Option (Grid 11) := box36653_14_gram658_leftRows.map Grid.ofRows
private theorem box36653_14_gram658_left_eq : splitChild? row36653Orientation.signs box36653_14_gram658_run0 0 0 0 8 (126695877778564) false = box36653_14_gram658_left := by decide +kernel

private def box36653_14_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram658_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram658_right : Option (Grid 11) := box36653_14_gram658_rightRows.map Grid.ofRows
private theorem box36653_14_gram658_right_eq : splitChild? row36653Orientation.signs box36653_14_gram658_run0 0 0 0 8 (126695877778564) true = box36653_14_gram658_right := by decide +kernel

private theorem box36653_14_gram659_run : box36653_14_gram658_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram658_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram658_left

private def box36653_14_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram658_left 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram659_left : Option (Grid 11) := box36653_14_gram659_leftRows.map Grid.ofRows
private theorem box36653_14_gram659_left_eq : splitChild? row36653Orientation.signs box36653_14_gram658_left 0 0 5 8 (-77382656350752) false = box36653_14_gram659_left := by decide +kernel

private def box36653_14_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram658_left 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram659_right : Option (Grid 11) := box36653_14_gram659_rightRows.map Grid.ofRows
private theorem box36653_14_gram659_right_eq : splitChild? row36653Orientation.signs box36653_14_gram658_left 0 0 5 8 (-77382656350752) true = box36653_14_gram659_right := by decide +kernel

private def box36653_14_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram659_left.bind (run row36653Orientation.signs 7 0x6052438032606520408560526580))).map Grid.toRows)
private def box36653_14_gram660_run0 : Option (Grid 11) := box36653_14_gram660_run0Rows.map Grid.ofRows
private theorem box36653_14_gram660_run0_eq : (box36653_14_gram659_left.bind (run row36653Orientation.signs 7 0x6052438032606520408560526580)) = box36653_14_gram660_run0 := by decide +kernel

private theorem box36653_14_gram660_run : box36653_14_gram659_left.bind (run row36653Orientation.signs 7 0x6052438032606520408560526580) = box36653_14_gram660_run0 :=
  box36653_14_gram660_run0_eq

private def box36653_14_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram660_run0 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram660_left : Option (Grid 11) := box36653_14_gram660_leftRows.map Grid.ofRows
private theorem box36653_14_gram660_left_eq : splitChild? row36653Orientation.signs box36653_14_gram660_run0 0 0 0 5 (188337404563329) false = box36653_14_gram660_left := by decide +kernel

private def box36653_14_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram660_run0 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram660_right : Option (Grid 11) := box36653_14_gram660_rightRows.map Grid.ofRows
private theorem box36653_14_gram660_right_eq : splitChild? row36653Orientation.signs box36653_14_gram660_run0 0 0 0 5 (188337404563329) true = box36653_14_gram660_right := by decide +kernel

private def box36653_14_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram660_left.bind (run row36653Orientation.signs 8 0x618464838130652053206120312032106052318081502150))).map Grid.toRows)
private def box36653_14_gram661_run0 : Option (Grid 11) := box36653_14_gram661_run0Rows.map Grid.ofRows
private theorem box36653_14_gram661_run0_eq : (box36653_14_gram660_left.bind (run row36653Orientation.signs 8 0x618464838130652053206120312032106052318081502150)) = box36653_14_gram661_run0 := by decide +kernel

private def box36653_14_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram661_run0.bind (run row36653Orientation.signs 4 0x6184648381306520))).map Grid.toRows)
private def box36653_14_gram661_run8 : Option (Grid 11) := box36653_14_gram661_run8Rows.map Grid.ofRows
private theorem box36653_14_gram661_run8_eq : (box36653_14_gram661_run0.bind (run row36653Orientation.signs 4 0x6184648381306520)) = box36653_14_gram661_run8 := by decide +kernel

private theorem box36653_14_gram661_run : box36653_14_gram660_left.bind (run row36653Orientation.signs 12 0x618464838130652053206120312032106052318081502150) = box36653_14_gram661_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x618464838130652053206120312032106052318081502150 box36653_14_gram661_run0_eq (box36653_14_gram661_run8_eq)

private def box36653_14_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram661_run8 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram661_left : Option (Grid 11) := box36653_14_gram661_leftRows.map Grid.ofRows
private theorem box36653_14_gram661_left_eq : splitChild? row36653Orientation.signs box36653_14_gram661_run8 0 0 0 8 (114367572421611) false = box36653_14_gram661_left := by decide +kernel

private def box36653_14_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram661_run8 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram661_right : Option (Grid 11) := box36653_14_gram661_rightRows.map Grid.ofRows
private theorem box36653_14_gram661_right_eq : splitChild? row36653Orientation.signs box36653_14_gram661_run8 0 0 0 8 (114367572421611) true = box36653_14_gram661_right := by decide +kernel

private def box36653_14_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram661_left.bind (run row36653Orientation.signs 8 0x4086605240524251405165316431543153a842866184a3546431543153804380318082508150))).map Grid.toRows)
private def box36653_14_gram662_run0 : Option (Grid 11) := box36653_14_gram662_run0Rows.map Grid.ofRows
private theorem box36653_14_gram662_run0_eq : (box36653_14_gram661_left.bind (run row36653Orientation.signs 8 0x4086605240524251405165316431543153a842866184a3546431543153804380318082508150)) = box36653_14_gram662_run0 := by decide +kernel

private def box36653_14_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram662_run0.bind (run row36653Orientation.signs 8 0x4086605240524251405165316431543153a842866184))).map Grid.toRows)
private def box36653_14_gram662_run8 : Option (Grid 11) := box36653_14_gram662_run8Rows.map Grid.ofRows
private theorem box36653_14_gram662_run8_eq : (box36653_14_gram662_run0.bind (run row36653Orientation.signs 8 0x4086605240524251405165316431543153a842866184)) = box36653_14_gram662_run8 := by decide +kernel

private def box36653_14_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram662_run8.bind (run row36653Orientation.signs 3 0x408660524052))).map Grid.toRows)
private def box36653_14_gram662_run16 : Option (Grid 11) := box36653_14_gram662_run16Rows.map Grid.ofRows
private theorem box36653_14_gram662_run16_eq : (box36653_14_gram662_run8.bind (run row36653Orientation.signs 3 0x408660524052)) = box36653_14_gram662_run16 := by decide +kernel

private theorem box36653_14_gram662_run : box36653_14_gram661_left.bind (run row36653Orientation.signs 19 0x4086605240524251405165316431543153a842866184a3546431543153804380318082508150) = box36653_14_gram662_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086605240524251405165316431543153a842866184a3546431543153804380318082508150 box36653_14_gram662_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4086605240524251405165316431543153a842866184 box36653_14_gram662_run8_eq (box36653_14_gram662_run16_eq))

def box36653_14_gram662 : Tree 11 := .close 19 0x4086605240524251405165316431543153a842866184a3546431543153804380318082508150
private theorem box36653_14_gram662_checked : box36653_14_gram662.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram661_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram662_run (by decide +kernel)

private def box36653_14_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram661_right.bind (run row36653Orientation.signs 8 0x40864063605240516531543153a86184a3546431543153804380318081508130))).map Grid.toRows)
private def box36653_14_gram663_run0 : Option (Grid 11) := box36653_14_gram663_run0Rows.map Grid.ofRows
private theorem box36653_14_gram663_run0_eq : (box36653_14_gram661_right.bind (run row36653Orientation.signs 8 0x40864063605240516531543153a86184a3546431543153804380318081508130)) = box36653_14_gram663_run0 := by decide +kernel

private def box36653_14_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram663_run0.bind (run row36653Orientation.signs 8 0x40864063605240516531543153a86184))).map Grid.toRows)
private def box36653_14_gram663_run8 : Option (Grid 11) := box36653_14_gram663_run8Rows.map Grid.ofRows
private theorem box36653_14_gram663_run8_eq : (box36653_14_gram663_run0.bind (run row36653Orientation.signs 8 0x40864063605240516531543153a86184)) = box36653_14_gram663_run8 := by decide +kernel

private theorem box36653_14_gram663_run : box36653_14_gram661_right.bind (run row36653Orientation.signs 16 0x40864063605240516531543153a86184a3546431543153804380318081508130) = box36653_14_gram663_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x40864063605240516531543153a86184a3546431543153804380318081508130 box36653_14_gram663_run0_eq (box36653_14_gram663_run8_eq)

def box36653_14_gram663 : Tree 11 := .close 16 0x40864063605240516531543153a86184a3546431543153804380318081508130
private theorem box36653_14_gram663_checked : box36653_14_gram663.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram661_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram663_run (by decide +kernel)

def box36653_14_gram661 : Tree 11 := .split 12 0x618464838130652053206120312032106052318081502150 0 8 (114367572421611) box36653_14_gram662 box36653_14_gram663
private theorem box36653_14_gram661_checked : box36653_14_gram661.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram660_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram661_run box36653_14_gram661_left_eq box36653_14_gram661_right_eq box36653_14_gram662_checked box36653_14_gram663_checked

private def box36653_14_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram660_right.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a3546143605240515431438065205320312065106184605240516431543143803180326064308130652053206120312032104085618460524051658054803180815021506520))).map Grid.toRows)
private def box36653_14_gram664_run0 : Option (Grid 11) := box36653_14_gram664_run0Rows.map Grid.ofRows
private theorem box36653_14_gram664_run0_eq : (box36653_14_gram660_right.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a3546143605240515431438065205320312065106184605240516431543143803180326064308130652053206120312032104085618460524051658054803180815021506520)) = box36653_14_gram664_run0 := by decide +kernel

private def box36653_14_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram664_run0.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a35461436052405154314380652053203120651061846052405164315431438031803260643081306520532061203120321040856184))).map Grid.toRows)
private def box36653_14_gram664_run8 : Option (Grid 11) := box36653_14_gram664_run8Rows.map Grid.ofRows
private theorem box36653_14_gram664_run8_eq : (box36653_14_gram664_run0.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a35461436052405154314380652053203120651061846052405164315431438031803260643081306520532061203120321040856184)) = box36653_14_gram664_run8 := by decide +kernel

private def box36653_14_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram664_run8.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a354614360524051543143806520532031206510618460524051643154314380318032606430))).map Grid.toRows)
private def box36653_14_gram664_run16 : Option (Grid 11) := box36653_14_gram664_run16Rows.map Grid.ofRows
private theorem box36653_14_gram664_run16_eq : (box36653_14_gram664_run8.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a354614360524051543143806520532031206510618460524051643154314380318032606430)) = box36653_14_gram664_run16 := by decide +kernel

private def box36653_14_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram664_run16.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a3546143605240515431438065205320312065106184))).map Grid.toRows)
private def box36653_14_gram664_run24 : Option (Grid 11) := box36653_14_gram664_run24Rows.map Grid.ofRows
private theorem box36653_14_gram664_run24_eq : (box36653_14_gram664_run16.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a3546143605240515431438065205320312065106184)) = box36653_14_gram664_run24 := by decide +kernel

private def box36653_14_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram664_run24.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a35461436052))).map Grid.toRows)
private def box36653_14_gram664_run32 : Option (Grid 11) := box36653_14_gram664_run32Rows.map Grid.ofRows
private theorem box36653_14_gram664_run32_eq : (box36653_14_gram664_run24.bind (run row36653Orientation.signs 8 0x614061204086605240516431543143806520651053a8a35461436052)) = box36653_14_gram664_run32 := by decide +kernel

private def box36653_14_gram664_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram664_run32.bind (run row36653Orientation.signs 6 0x614061204086605240516431))).map Grid.toRows)
private def box36653_14_gram664_run40 : Option (Grid 11) := box36653_14_gram664_run40Rows.map Grid.ofRows
private theorem box36653_14_gram664_run40_eq : (box36653_14_gram664_run32.bind (run row36653Orientation.signs 6 0x614061204086605240516431)) = box36653_14_gram664_run40 := by decide +kernel

private theorem box36653_14_gram664_run : box36653_14_gram660_right.bind (run row36653Orientation.signs 46 0x614061204086605240516431543143806520651053a8a3546143605240515431438065205320312065106184605240516431543143803180326064308130652053206120312032104085618460524051658054803180815021506520) = box36653_14_gram664_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x614061204086605240516431543143806520651053a8a3546143605240515431438065205320312065106184605240516431543143803180326064308130652053206120312032104085618460524051658054803180815021506520 box36653_14_gram664_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x614061204086605240516431543143806520651053a8a35461436052405154314380652053203120651061846052405164315431438031803260643081306520532061203120321040856184 box36653_14_gram664_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x614061204086605240516431543143806520651053a8a354614360524051543143806520532031206510618460524051643154314380318032606430 box36653_14_gram664_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x614061204086605240516431543143806520651053a8a3546143605240515431438065205320312065106184 box36653_14_gram664_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x614061204086605240516431543143806520651053a8a35461436052 box36653_14_gram664_run32_eq (box36653_14_gram664_run40_eq)))))

def box36653_14_gram664 : Tree 11 := .close 46 0x614061204086605240516431543143806520651053a8a3546143605240515431438065205320312065106184605240516431543143803180326064308130652053206120312032104085618460524051658054803180815021506520
private theorem box36653_14_gram664_checked : box36653_14_gram664.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram660_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram664_run (by decide +kernel)

def box36653_14_gram660 : Tree 11 := .split 7 0x6052438032606520408560526580 0 5 (188337404563329) box36653_14_gram661 box36653_14_gram664
private theorem box36653_14_gram660_checked : box36653_14_gram660.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram659_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram660_run box36653_14_gram660_left_eq box36653_14_gram660_right_eq box36653_14_gram661_checked box36653_14_gram664_checked

private theorem box36653_14_gram665_run : box36653_14_gram659_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram659_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram659_right

private def box36653_14_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram659_right 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram665_left : Option (Grid 11) := box36653_14_gram665_leftRows.map Grid.ofRows
private theorem box36653_14_gram665_left_eq : splitChild? row36653Orientation.signs box36653_14_gram659_right 0 0 0 5 (188337404563329) false = box36653_14_gram665_left := by decide +kernel

private def box36653_14_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram659_right 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram665_right : Option (Grid 11) := box36653_14_gram665_rightRows.map Grid.ofRows
private theorem box36653_14_gram665_right_eq : splitChild? row36653Orientation.signs box36653_14_gram659_right 0 0 0 5 (188337404563329) true = box36653_14_gram665_right := by decide +kernel

private def box36653_14_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram665_left.bind (run row36653Orientation.signs 8 0x61206032532032104251318081502150))).map Grid.toRows)
private def box36653_14_gram666_run0 : Option (Grid 11) := box36653_14_gram666_run0Rows.map Grid.ofRows
private theorem box36653_14_gram666_run0_eq : (box36653_14_gram665_left.bind (run row36653Orientation.signs 8 0x61206032532032104251318081502150)) = box36653_14_gram666_run0 := by decide +kernel

private theorem box36653_14_gram666_run : box36653_14_gram665_left.bind (run row36653Orientation.signs 8 0x61206032532032104251318081502150) = box36653_14_gram666_run0 :=
  box36653_14_gram666_run0_eq

private def box36653_14_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram666_run0 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram666_left : Option (Grid 11) := box36653_14_gram666_leftRows.map Grid.ofRows
private theorem box36653_14_gram666_left_eq : splitChild? row36653Orientation.signs box36653_14_gram666_run0 0 0 0 8 (114367572421611) false = box36653_14_gram666_left := by decide +kernel

private def box36653_14_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram666_run0 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram666_right : Option (Grid 11) := box36653_14_gram666_rightRows.map Grid.ofRows
private theorem box36653_14_gram666_right_eq : splitChild? row36653Orientation.signs box36653_14_gram666_run0 0 0 0 8 (114367572421611) true = box36653_14_gram666_right := by decide +kernel

private def box36653_14_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram666_left.bind (run row36653Orientation.signs 8 0x43214380321042863184408364536582824143214286643142314380321061846483408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram667_run0 : Option (Grid 11) := box36653_14_gram667_run0Rows.map Grid.ofRows
private theorem box36653_14_gram667_run0_eq : (box36653_14_gram666_left.bind (run row36653Orientation.signs 8 0x43214380321042863184408364536582824143214286643142314380321061846483408153804380318082508150)) = box36653_14_gram667_run0 := by decide +kernel

private def box36653_14_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram667_run0.bind (run row36653Orientation.signs 8 0x432143803210428631844083645365828241432142866431423143803210))).map Grid.toRows)
private def box36653_14_gram667_run8 : Option (Grid 11) := box36653_14_gram667_run8Rows.map Grid.ofRows
private theorem box36653_14_gram667_run8_eq : (box36653_14_gram667_run0.bind (run row36653Orientation.signs 8 0x432143803210428631844083645365828241432142866431423143803210)) = box36653_14_gram667_run8 := by decide +kernel

private def box36653_14_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram667_run8.bind (run row36653Orientation.signs 7 0x4321438032104286318440836453))).map Grid.toRows)
private def box36653_14_gram667_run16 : Option (Grid 11) := box36653_14_gram667_run16Rows.map Grid.ofRows
private theorem box36653_14_gram667_run16_eq : (box36653_14_gram667_run8.bind (run row36653Orientation.signs 7 0x4321438032104286318440836453)) = box36653_14_gram667_run16 := by decide +kernel

private theorem box36653_14_gram667_run : box36653_14_gram666_left.bind (run row36653Orientation.signs 23 0x43214380321042863184408364536582824143214286643142314380321061846483408153804380318082508150) = box36653_14_gram667_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x43214380321042863184408364536582824143214286643142314380321061846483408153804380318082508150 box36653_14_gram667_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x432143803210428631844083645365828241432142866431423143803210 box36653_14_gram667_run8_eq (box36653_14_gram667_run16_eq))

def box36653_14_gram667 : Tree 11 := .close 23 0x43214380321042863184408364536582824143214286643142314380321061846483408153804380318082508150
private theorem box36653_14_gram667_checked : box36653_14_gram667.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram666_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram667_run (by decide +kernel)

private def box36653_14_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram666_right.bind (run row36653Orientation.signs 8 0x8261824142318140612042866184408364536052405165315431432153a842866184a3546431a384618464536582543153804380318082508150))).map Grid.toRows)
private def box36653_14_gram668_run0 : Option (Grid 11) := box36653_14_gram668_run0Rows.map Grid.ofRows
private theorem box36653_14_gram668_run0_eq : (box36653_14_gram666_right.bind (run row36653Orientation.signs 8 0x8261824142318140612042866184408364536052405165315431432153a842866184a3546431a384618464536582543153804380318082508150)) = box36653_14_gram668_run0 := by decide +kernel

private def box36653_14_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram668_run0.bind (run row36653Orientation.signs 8 0x8261824142318140612042866184408364536052405165315431432153a842866184a3546431a3846184))).map Grid.toRows)
private def box36653_14_gram668_run8 : Option (Grid 11) := box36653_14_gram668_run8Rows.map Grid.ofRows
private theorem box36653_14_gram668_run8_eq : (box36653_14_gram668_run0.bind (run row36653Orientation.signs 8 0x8261824142318140612042866184408364536052405165315431432153a842866184a3546431a3846184)) = box36653_14_gram668_run8 := by decide +kernel

private def box36653_14_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram668_run8.bind (run row36653Orientation.signs 8 0x8261824142318140612042866184408364536052405165315431))).map Grid.toRows)
private def box36653_14_gram668_run16 : Option (Grid 11) := box36653_14_gram668_run16Rows.map Grid.ofRows
private theorem box36653_14_gram668_run16_eq : (box36653_14_gram668_run8.bind (run row36653Orientation.signs 8 0x8261824142318140612042866184408364536052405165315431)) = box36653_14_gram668_run16 := by decide +kernel

private def box36653_14_gram668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram668_run16.bind (run row36653Orientation.signs 5 0x82618241423181406120))).map Grid.toRows)
private def box36653_14_gram668_run24 : Option (Grid 11) := box36653_14_gram668_run24Rows.map Grid.ofRows
private theorem box36653_14_gram668_run24_eq : (box36653_14_gram668_run16.bind (run row36653Orientation.signs 5 0x82618241423181406120)) = box36653_14_gram668_run24 := by decide +kernel

private theorem box36653_14_gram668_run : box36653_14_gram666_right.bind (run row36653Orientation.signs 29 0x8261824142318140612042866184408364536052405165315431432153a842866184a3546431a384618464536582543153804380318082508150) = box36653_14_gram668_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x8261824142318140612042866184408364536052405165315431432153a842866184a3546431a384618464536582543153804380318082508150 box36653_14_gram668_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x8261824142318140612042866184408364536052405165315431432153a842866184a3546431a3846184 box36653_14_gram668_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8261824142318140612042866184408364536052405165315431 box36653_14_gram668_run16_eq (box36653_14_gram668_run24_eq)))

def box36653_14_gram668 : Tree 11 := .close 29 0x8261824142318140612042866184408364536052405165315431432153a842866184a3546431a384618464536582543153804380318082508150
private theorem box36653_14_gram668_checked : box36653_14_gram668.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram666_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram668_run (by decide +kernel)

def box36653_14_gram666 : Tree 11 := .split 8 0x61206032532032104251318081502150 0 8 (114367572421611) box36653_14_gram667 box36653_14_gram668
private theorem box36653_14_gram666_checked : box36653_14_gram666.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram665_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram666_run box36653_14_gram666_left_eq box36653_14_gram666_right_eq box36653_14_gram667_checked box36653_14_gram668_checked

private def box36653_14_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram665_right.bind (run row36653Orientation.signs 8 0x5320612031206032321042513180815021506520))).map Grid.toRows)
private def box36653_14_gram669_run0 : Option (Grid 11) := box36653_14_gram669_run0Rows.map Grid.ofRows
private theorem box36653_14_gram669_run0_eq : (box36653_14_gram665_right.bind (run row36653Orientation.signs 8 0x5320612031206032321042513180815021506520)) = box36653_14_gram669_run0 := by decide +kernel

private def box36653_14_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram669_run0.bind (run row36653Orientation.signs 2 0x53206120))).map Grid.toRows)
private def box36653_14_gram669_run8 : Option (Grid 11) := box36653_14_gram669_run8Rows.map Grid.ofRows
private theorem box36653_14_gram669_run8_eq : (box36653_14_gram669_run0.bind (run row36653Orientation.signs 2 0x53206120)) = box36653_14_gram669_run8 := by decide +kernel

private theorem box36653_14_gram669_run : box36653_14_gram665_right.bind (run row36653Orientation.signs 10 0x5320612031206032321042513180815021506520) = box36653_14_gram669_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5320612031206032321042513180815021506520 box36653_14_gram669_run0_eq (box36653_14_gram669_run8_eq)

private def box36653_14_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram669_run8 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram669_left : Option (Grid 11) := box36653_14_gram669_leftRows.map Grid.ofRows
private theorem box36653_14_gram669_left_eq : splitChild? row36653Orientation.signs box36653_14_gram669_run8 0 0 0 8 (114367572421611) false = box36653_14_gram669_left := by decide +kernel

private def box36653_14_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram669_run8 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram669_right : Option (Grid 11) := box36653_14_gram669_rightRows.map Grid.ofRows
private theorem box36653_14_gram669_right_eq : splitChild? row36653Orientation.signs box36653_14_gram669_run8 0 0 0 8 (114367572421611) true = box36653_14_gram669_right := by decide +kernel

private def box36653_14_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram669_left.bind (run row36653Orientation.signs 8 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a3544083605240516431543143214286618465436431423143803210618464534051543153804380318082508150))).map Grid.toRows)
private def box36653_14_gram670_run0 : Option (Grid 11) := box36653_14_gram670_run0Rows.map Grid.ofRows
private theorem box36653_14_gram670_run0_eq : (box36653_14_gram669_left.bind (run row36653Orientation.signs 8 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a3544083605240516431543143214286618465436431423143803210618464534051543153804380318082508150)) = box36653_14_gram670_run0 := by decide +kernel

private def box36653_14_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram670_run0.bind (run row36653Orientation.signs 8 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a35440836052405164315431432142866184654364314231438032106184))).map Grid.toRows)
private def box36653_14_gram670_run8 : Option (Grid 11) := box36653_14_gram670_run8Rows.map Grid.ofRows
private theorem box36653_14_gram670_run8_eq : (box36653_14_gram670_run0.bind (run row36653Orientation.signs 8 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a35440836052405164315431432142866184654364314231438032106184)) = box36653_14_gram670_run8 := by decide +kernel

private def box36653_14_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram670_run8.bind (run row36653Orientation.signs 8 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a354408360524051643154314321))).map Grid.toRows)
private def box36653_14_gram670_run16 : Option (Grid 11) := box36653_14_gram670_run16Rows.map Grid.ofRows
private theorem box36653_14_gram670_run16_eq : (box36653_14_gram670_run8.bind (run row36653Orientation.signs 8 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a354408360524051643154314321)) = box36653_14_gram670_run16 := by decide +kernel

private def box36653_14_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram670_run16.bind (run row36653Orientation.signs 8 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a84286))).map Grid.toRows)
private def box36653_14_gram670_run24 : Option (Grid 11) := box36653_14_gram670_run24Rows.map Grid.ofRows
private theorem box36653_14_gram670_run24_eq : (box36653_14_gram670_run16.bind (run row36653Orientation.signs 8 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a84286)) = box36653_14_gram670_run24 := by decide +kernel

private def box36653_14_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram670_run24.bind (run row36653Orientation.signs 8 0x80328261824132414231432143803180326081406120428661844083645360524051))).map Grid.toRows)
private def box36653_14_gram670_run32 : Option (Grid 11) := box36653_14_gram670_run32Rows.map Grid.ofRows
private theorem box36653_14_gram670_run32_eq : (box36653_14_gram670_run24.bind (run row36653Orientation.signs 8 0x80328261824132414231432143803180326081406120428661844083645360524051)) = box36653_14_gram670_run32 := by decide +kernel

private def box36653_14_gram670_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram670_run32.bind (run row36653Orientation.signs 8 0x803282618241324142314321438031803260))).map Grid.toRows)
private def box36653_14_gram670_run40 : Option (Grid 11) := box36653_14_gram670_run40Rows.map Grid.ofRows
private theorem box36653_14_gram670_run40_eq : (box36653_14_gram670_run32.bind (run row36653Orientation.signs 8 0x803282618241324142314321438031803260)) = box36653_14_gram670_run40 := by decide +kernel

private def box36653_14_gram670_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram670_run40.bind (run row36653Orientation.signs 1 0x8032))).map Grid.toRows)
private def box36653_14_gram670_run48 : Option (Grid 11) := box36653_14_gram670_run48Rows.map Grid.ofRows
private theorem box36653_14_gram670_run48_eq : (box36653_14_gram670_run40.bind (run row36653Orientation.signs 1 0x8032)) = box36653_14_gram670_run48 := by decide +kernel

private theorem box36653_14_gram670_run : box36653_14_gram669_left.bind (run row36653Orientation.signs 49 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a3544083605240516431543143214286618465436431423143803210618464534051543153804380318082508150) = box36653_14_gram670_run48 :=
  run_from_eq row36653Orientation.signs 8 41 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a3544083605240516431543143214286618465436431423143803210618464534051543153804380318082508150 box36653_14_gram670_run0_eq (run_from_eq row36653Orientation.signs 8 33 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a35440836052405164315431432142866184654364314231438032106184 box36653_14_gram670_run8_eq (run_from_eq row36653Orientation.signs 8 25 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a354408360524051643154314321 box36653_14_gram670_run16_eq (run_from_eq row36653Orientation.signs 8 17 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a84286 box36653_14_gram670_run24_eq (run_from_eq row36653Orientation.signs 8 9 0x80328261824132414231432143803180326081406120428661844083645360524051 box36653_14_gram670_run32_eq (run_from_eq row36653Orientation.signs 8 1 0x803282618241324142314321438031803260 box36653_14_gram670_run40_eq (box36653_14_gram670_run48_eq))))))

def box36653_14_gram670 : Tree 11 := .close 49 0x8032826182413241423143214380318032608140612042866184408364536052405165314321438032606520541053a842866184a3544083605240516431543143214286618465436431423143803210618464534051543153804380318082508150
private theorem box36653_14_gram670_checked : box36653_14_gram670.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram669_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram670_run (by decide +kernel)

private def box36653_14_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram669_right.bind (run row36653Orientation.signs 8 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a354614360526431543153804380652061205310408561846453654360524051543165805380438031808150))).map Grid.toRows)
private def box36653_14_gram671_run0 : Option (Grid 11) := box36653_14_gram671_run0Rows.map Grid.ofRows
private theorem box36653_14_gram671_run0_eq : (box36653_14_gram669_right.bind (run row36653Orientation.signs 8 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a354614360526431543153804380652061205310408561846453654360524051543165805380438031808150)) = box36653_14_gram671_run0 := by decide +kernel

private def box36653_14_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram671_run0.bind (run row36653Orientation.signs 8 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a3546143605264315431538043806520612053104085618464536543))).map Grid.toRows)
private def box36653_14_gram671_run8 : Option (Grid 11) := box36653_14_gram671_run8Rows.map Grid.ofRows
private theorem box36653_14_gram671_run8_eq : (box36653_14_gram671_run0.bind (run row36653Orientation.signs 8 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a3546143605264315431538043806520612053104085618464536543)) = box36653_14_gram671_run8 := by decide +kernel

private def box36653_14_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram671_run8.bind (run row36653Orientation.signs 8 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a35461436052643154315380))).map Grid.toRows)
private def box36653_14_gram671_run16 : Option (Grid 11) := box36653_14_gram671_run16Rows.map Grid.ofRows
private theorem box36653_14_gram671_run16_eq : (box36653_14_gram671_run8.bind (run row36653Orientation.signs 8 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a35461436052643154315380)) = box36653_14_gram671_run16 := by decide +kernel

private def box36653_14_gram671_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram671_run16.bind (run row36653Orientation.signs 8 0x6431632143803180814061406430612043104086648540636052405165316431))).map Grid.toRows)
private def box36653_14_gram671_run24 : Option (Grid 11) := box36653_14_gram671_run24Rows.map Grid.ofRows
private theorem box36653_14_gram671_run24_eq : (box36653_14_gram671_run16.bind (run row36653Orientation.signs 8 0x6431632143803180814061406430612043104086648540636052405165316431)) = box36653_14_gram671_run24 := by decide +kernel

private def box36653_14_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram671_run24.bind (run row36653Orientation.signs 8 0x64316321438031808140614064306120))).map Grid.toRows)
private def box36653_14_gram671_run32 : Option (Grid 11) := box36653_14_gram671_run32Rows.map Grid.ofRows
private theorem box36653_14_gram671_run32_eq : (box36653_14_gram671_run24.bind (run row36653Orientation.signs 8 0x64316321438031808140614064306120)) = box36653_14_gram671_run32 := by decide +kernel

private theorem box36653_14_gram671_run : box36653_14_gram669_right.bind (run row36653Orientation.signs 40 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a354614360526431543153804380652061205310408561846453654360524051543165805380438031808150) = box36653_14_gram671_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a354614360526431543153804380652061205310408561846453654360524051543165805380438031808150 box36653_14_gram671_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a3546143605264315431538043806520612053104085618464536543 box36653_14_gram671_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a35461436052643154315380 box36653_14_gram671_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x6431632143803180814061406430612043104086648540636052405165316431 box36653_14_gram671_run24_eq (box36653_14_gram671_run32_eq))))

def box36653_14_gram671 : Tree 11 := .close 40 0x6431632143803180814061406430612043104086648540636052405165316431652053a8a354614360526431543153804380652061205310408561846453654360524051543165805380438031808150
private theorem box36653_14_gram671_checked : box36653_14_gram671.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram669_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram671_run (by decide +kernel)

def box36653_14_gram669 : Tree 11 := .split 10 0x5320612031206032321042513180815021506520 0 8 (114367572421611) box36653_14_gram670 box36653_14_gram671
private theorem box36653_14_gram669_checked : box36653_14_gram669.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram665_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram669_run box36653_14_gram669_left_eq box36653_14_gram669_right_eq box36653_14_gram670_checked box36653_14_gram671_checked

def box36653_14_gram665 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram666 box36653_14_gram669
private theorem box36653_14_gram665_checked : box36653_14_gram665.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram659_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram665_run box36653_14_gram665_left_eq box36653_14_gram665_right_eq box36653_14_gram666_checked box36653_14_gram669_checked

def box36653_14_gram659 : Tree 11 := .split 0 0x0 5 8 (-77382656350752) box36653_14_gram660 box36653_14_gram665
private theorem box36653_14_gram659_checked : box36653_14_gram659.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram658_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram659_run box36653_14_gram659_left_eq box36653_14_gram659_right_eq box36653_14_gram660_checked box36653_14_gram665_checked

private def box36653_14_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram658_right.bind (run row36653Orientation.signs 7 0x8130312040856483605265804380))).map Grid.toRows)
private def box36653_14_gram672_run0 : Option (Grid 11) := box36653_14_gram672_run0Rows.map Grid.ofRows
private theorem box36653_14_gram672_run0_eq : (box36653_14_gram658_right.bind (run row36653Orientation.signs 7 0x8130312040856483605265804380)) = box36653_14_gram672_run0 := by decide +kernel

private theorem box36653_14_gram672_run : box36653_14_gram658_right.bind (run row36653Orientation.signs 7 0x8130312040856483605265804380) = box36653_14_gram672_run0 :=
  box36653_14_gram672_run0_eq

private def box36653_14_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram672_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram672_left : Option (Grid 11) := box36653_14_gram672_leftRows.map Grid.ofRows
private theorem box36653_14_gram672_left_eq : splitChild? row36653Orientation.signs box36653_14_gram672_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram672_left := by decide +kernel

private def box36653_14_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram672_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram672_right : Option (Grid 11) := box36653_14_gram672_rightRows.map Grid.ofRows
private theorem box36653_14_gram672_right_eq : splitChild? row36653Orientation.signs box36653_14_gram672_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram672_right := by decide +kernel

private def box36653_14_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram672_left.bind (run row36653Orientation.signs 8 0x6054546340636453506260524051653154315360436031606520612053a8a35461436052405164314380536065205320612054103210408561846052405165805480318081506520))).map Grid.toRows)
private def box36653_14_gram673_run0 : Option (Grid 11) := box36653_14_gram673_run0Rows.map Grid.ofRows
private theorem box36653_14_gram673_run0_eq : (box36653_14_gram672_left.bind (run row36653Orientation.signs 8 0x6054546340636453506260524051653154315360436031606520612053a8a35461436052405164314380536065205320612054103210408561846052405165805480318081506520)) = box36653_14_gram673_run0 := by decide +kernel

private def box36653_14_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram673_run0.bind (run row36653Orientation.signs 8 0x6054546340636453506260524051653154315360436031606520612053a8a354614360524051643143805360652053206120541032104085))).map Grid.toRows)
private def box36653_14_gram673_run8 : Option (Grid 11) := box36653_14_gram673_run8Rows.map Grid.ofRows
private theorem box36653_14_gram673_run8_eq : (box36653_14_gram673_run0.bind (run row36653Orientation.signs 8 0x6054546340636453506260524051653154315360436031606520612053a8a354614360524051643143805360652053206120541032104085)) = box36653_14_gram673_run8 := by decide +kernel

private def box36653_14_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram673_run8.bind (run row36653Orientation.signs 8 0x6054546340636453506260524051653154315360436031606520612053a8a3546143605240516431))).map Grid.toRows)
private def box36653_14_gram673_run16 : Option (Grid 11) := box36653_14_gram673_run16Rows.map Grid.ofRows
private theorem box36653_14_gram673_run16_eq : (box36653_14_gram673_run8.bind (run row36653Orientation.signs 8 0x6054546340636453506260524051653154315360436031606520612053a8a3546143605240516431)) = box36653_14_gram673_run16 := by decide +kernel

private def box36653_14_gram673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram673_run16.bind (run row36653Orientation.signs 8 0x605454634063645350626052405165315431536043603160))).map Grid.toRows)
private def box36653_14_gram673_run24 : Option (Grid 11) := box36653_14_gram673_run24Rows.map Grid.ofRows
private theorem box36653_14_gram673_run24_eq : (box36653_14_gram673_run16.bind (run row36653Orientation.signs 8 0x605454634063645350626052405165315431536043603160)) = box36653_14_gram673_run24 := by decide +kernel

private def box36653_14_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram673_run24.bind (run row36653Orientation.signs 4 0x6054546340636453))).map Grid.toRows)
private def box36653_14_gram673_run32 : Option (Grid 11) := box36653_14_gram673_run32Rows.map Grid.ofRows
private theorem box36653_14_gram673_run32_eq : (box36653_14_gram673_run24.bind (run row36653Orientation.signs 4 0x6054546340636453)) = box36653_14_gram673_run32 := by decide +kernel

private theorem box36653_14_gram673_run : box36653_14_gram672_left.bind (run row36653Orientation.signs 36 0x6054546340636453506260524051653154315360436031606520612053a8a35461436052405164314380536065205320612054103210408561846052405165805480318081506520) = box36653_14_gram673_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x6054546340636453506260524051653154315360436031606520612053a8a35461436052405164314380536065205320612054103210408561846052405165805480318081506520 box36653_14_gram673_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x6054546340636453506260524051653154315360436031606520612053a8a354614360524051643143805360652053206120541032104085 box36653_14_gram673_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x6054546340636453506260524051653154315360436031606520612053a8a3546143605240516431 box36653_14_gram673_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x605454634063645350626052405165315431536043603160 box36653_14_gram673_run24_eq (box36653_14_gram673_run32_eq))))

def box36653_14_gram673 : Tree 11 := .close 36 0x6054546340636453506260524051653154315360436031606520612053a8a35461436052405164314380536065205320612054103210408561846052405165805480318081506520
private theorem box36653_14_gram673_checked : box36653_14_gram673.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram672_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram673_run (by decide +kernel)

private def box36653_14_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram672_right.bind (run row36653Orientation.signs 8 0x53a8a384648343806052652060526520))).map Grid.toRows)
private def box36653_14_gram674_run0 : Option (Grid 11) := box36653_14_gram674_run0Rows.map Grid.ofRows
private theorem box36653_14_gram674_run0_eq : (box36653_14_gram672_right.bind (run row36653Orientation.signs 8 0x53a8a384648343806052652060526520)) = box36653_14_gram674_run0 := by decide +kernel

private theorem box36653_14_gram674_run : box36653_14_gram672_right.bind (run row36653Orientation.signs 8 0x53a8a384648343806052652060526520) = box36653_14_gram674_run0 :=
  box36653_14_gram674_run0_eq

private def box36653_14_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram674_run0 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram674_left : Option (Grid 11) := box36653_14_gram674_leftRows.map Grid.ofRows
private theorem box36653_14_gram674_left_eq : splitChild? row36653Orientation.signs box36653_14_gram674_run0 0 0 0 5 (188337404563329) false = box36653_14_gram674_left := by decide +kernel

private def box36653_14_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram674_run0 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram674_right : Option (Grid 11) := box36653_14_gram674_rightRows.map Grid.ofRows
private theorem box36653_14_gram674_right_eq : splitChild? row36653Orientation.signs box36653_14_gram674_run0 0 0 0 5 (188337404563329) true = box36653_14_gram674_right := by decide +kernel

private def box36653_14_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram674_left.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a3846184605232614051643154314380813065206120312061846052405164315431326081306520612031205310618460523180815021506520))).map Grid.toRows)
private def box36653_14_gram675_run0 : Option (Grid 11) := box36653_14_gram675_run0Rows.map Grid.ofRows
private theorem box36653_14_gram675_run0_eq : (box36653_14_gram674_left.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a3846184605232614051643154314380813065206120312061846052405164315431326081306520612031205310618460523180815021506520)) = box36653_14_gram675_run0 := by decide +kernel

private def box36653_14_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run0.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a38461846052326140516431543143808130652061203120618460524051643154313260813065206120))).map Grid.toRows)
private def box36653_14_gram675_run8 : Option (Grid 11) := box36653_14_gram675_run8Rows.map Grid.ofRows
private theorem box36653_14_gram675_run8_eq : (box36653_14_gram675_run0.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a38461846052326140516431543143808130652061203120618460524051643154313260813065206120)) = box36653_14_gram675_run8 := by decide +kernel

private def box36653_14_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run8.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a384618460523261405164315431438081306520612031206184))).map Grid.toRows)
private def box36653_14_gram675_run16 : Option (Grid 11) := box36653_14_gram675_run16Rows.map Grid.ofRows
private theorem box36653_14_gram675_run16_eq : (box36653_14_gram675_run8.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a384618460523261405164315431438081306520612031206184)) = box36653_14_gram675_run16 := by decide +kernel

private def box36653_14_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run16.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a3846184605232614051))).map Grid.toRows)
private def box36653_14_gram675_run24 : Option (Grid 11) := box36653_14_gram675_run24Rows.map Grid.ofRows
private theorem box36653_14_gram675_run24_eq : (box36653_14_gram675_run16.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a3846184605232614051)) = box36653_14_gram675_run24 := by decide +kernel

private def box36653_14_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run24.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a354605232614051643154314380326065205320))).map Grid.toRows)
private def box36653_14_gram675_run32 : Option (Grid 11) := box36653_14_gram675_run32Rows.map Grid.ofRows
private theorem box36653_14_gram675_run32_eq : (box36653_14_gram675_run24.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a354605232614051643154314380326065205320)) = box36653_14_gram675_run32 := by decide +kernel

private def box36653_14_gram675_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run32.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052))).map Grid.toRows)
private def box36653_14_gram675_run40 : Option (Grid 11) := box36653_14_gram675_run40Rows.map Grid.ofRows
private theorem box36653_14_gram675_run40_eq : (box36653_14_gram675_run32.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052)) = box36653_14_gram675_run40 := by decide +kernel

private def box36653_14_gram675_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run40.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520))).map Grid.toRows)
private def box36653_14_gram675_run48 : Option (Grid 11) := box36653_14_gram675_run48Rows.map Grid.ofRows
private theorem box36653_14_gram675_run48_eq : (box36653_14_gram675_run40.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520)) = box36653_14_gram675_run48 := by decide +kernel

private def box36653_14_gram675_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run48.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a3544063))).map Grid.toRows)
private def box36653_14_gram675_run56 : Option (Grid 11) := box36653_14_gram675_run56Rows.map Grid.ofRows
private theorem box36653_14_gram675_run56_eq : (box36653_14_gram675_run48.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380316065205320651053a86184a3544063)) = box36653_14_gram675_run56 := by decide +kernel

private def box36653_14_gram675_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run56.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380))).map Grid.toRows)
private def box36653_14_gram675_run64 : Option (Grid 11) := box36653_14_gram675_run64Rows.map Grid.ofRows
private theorem box36653_14_gram675_run64_eq : (box36653_14_gram675_run56.bind (run row36653Orientation.signs 8 0x5041548664856584546340636453605254314380)) = box36653_14_gram675_run64 := by decide +kernel

private def box36653_14_gram675_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram675_run64.bind (run row36653Orientation.signs 2 0x50415486))).map Grid.toRows)
private def box36653_14_gram675_run72 : Option (Grid 11) := box36653_14_gram675_run72Rows.map Grid.ofRows
private theorem box36653_14_gram675_run72_eq : (box36653_14_gram675_run64.bind (run row36653Orientation.signs 2 0x50415486)) = box36653_14_gram675_run72 := by decide +kernel

private theorem box36653_14_gram675_run : box36653_14_gram674_left.bind (run row36653Orientation.signs 74 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a3846184605232614051643154314380813065206120312061846052405164315431326081306520612031205310618460523180815021506520) = box36653_14_gram675_run72 :=
  run_from_eq row36653Orientation.signs 8 66 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a3846184605232614051643154314380813065206120312061846052405164315431326081306520612031205310618460523180815021506520 box36653_14_gram675_run0_eq (run_from_eq row36653Orientation.signs 8 58 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a38461846052326140516431543143808130652061203120618460524051643154313260813065206120 box36653_14_gram675_run8_eq (run_from_eq row36653Orientation.signs 8 50 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a384618460523261405164315431438081306520612031206184 box36653_14_gram675_run16_eq (run_from_eq row36653Orientation.signs 8 42 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a3846184605232614051 box36653_14_gram675_run24_eq (run_from_eq row36653Orientation.signs 8 34 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a354605232614051643154314380326065205320 box36653_14_gram675_run32_eq (run_from_eq row36653Orientation.signs 8 26 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052 box36653_14_gram675_run40_eq (run_from_eq row36653Orientation.signs 8 18 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520 box36653_14_gram675_run48_eq (run_from_eq row36653Orientation.signs 8 10 0x5041548664856584546340636453605254314380316065205320651053a86184a3544063 box36653_14_gram675_run56_eq (run_from_eq row36653Orientation.signs 8 2 0x5041548664856584546340636453605254314380 box36653_14_gram675_run64_eq (box36653_14_gram675_run72_eq)))))))))

def box36653_14_gram675 : Tree 11 := .close 74 0x5041548664856584546340636453605254314380316065205320651053a86184a354406360523261405164315431438081306520532061203120651053a86184a3546052326140516431543143803260652053206120651053a8a3846184605232614051643154314380813065206120312061846052405164315431326081306520612031205310618460523180815021506520
private theorem box36653_14_gram675_checked : box36653_14_gram675.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram674_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram675_run (by decide +kernel)

private def box36653_14_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram674_right.bind (run row36653Orientation.signs 8 0x6043605240515431438031606520651053a85486648565846184a354605240516431543143808130652053206120312032104085618460524051658054803180815021506520))).map Grid.toRows)
private def box36653_14_gram676_run0 : Option (Grid 11) := box36653_14_gram676_run0Rows.map Grid.ofRows
private theorem box36653_14_gram676_run0_eq : (box36653_14_gram674_right.bind (run row36653Orientation.signs 8 0x6043605240515431438031606520651053a85486648565846184a354605240516431543143808130652053206120312032104085618460524051658054803180815021506520)) = box36653_14_gram676_run0 := by decide +kernel

private def box36653_14_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram676_run0.bind (run row36653Orientation.signs 8 0x6043605240515431438031606520651053a85486648565846184a3546052405164315431438081306520532061203120321040856184))).map Grid.toRows)
private def box36653_14_gram676_run8 : Option (Grid 11) := box36653_14_gram676_run8Rows.map Grid.ofRows
private theorem box36653_14_gram676_run8_eq : (box36653_14_gram676_run0.bind (run row36653Orientation.signs 8 0x6043605240515431438031606520651053a85486648565846184a3546052405164315431438081306520532061203120321040856184)) = box36653_14_gram676_run8 := by decide +kernel

private def box36653_14_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram676_run8.bind (run row36653Orientation.signs 8 0x6043605240515431438031606520651053a85486648565846184a35460524051643154314380))).map Grid.toRows)
private def box36653_14_gram676_run16 : Option (Grid 11) := box36653_14_gram676_run16Rows.map Grid.ofRows
private theorem box36653_14_gram676_run16_eq : (box36653_14_gram676_run8.bind (run row36653Orientation.signs 8 0x6043605240515431438031606520651053a85486648565846184a35460524051643154314380)) = box36653_14_gram676_run16 := by decide +kernel

private def box36653_14_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram676_run16.bind (run row36653Orientation.signs 8 0x6043605240515431438031606520651053a854866485))).map Grid.toRows)
private def box36653_14_gram676_run24 : Option (Grid 11) := box36653_14_gram676_run24Rows.map Grid.ofRows
private theorem box36653_14_gram676_run24_eq : (box36653_14_gram676_run16.bind (run row36653Orientation.signs 8 0x6043605240515431438031606520651053a854866485)) = box36653_14_gram676_run24 := by decide +kernel

private def box36653_14_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram676_run24.bind (run row36653Orientation.signs 3 0x604360524051))).map Grid.toRows)
private def box36653_14_gram676_run32 : Option (Grid 11) := box36653_14_gram676_run32Rows.map Grid.ofRows
private theorem box36653_14_gram676_run32_eq : (box36653_14_gram676_run24.bind (run row36653Orientation.signs 3 0x604360524051)) = box36653_14_gram676_run32 := by decide +kernel

private theorem box36653_14_gram676_run : box36653_14_gram674_right.bind (run row36653Orientation.signs 35 0x6043605240515431438031606520651053a85486648565846184a354605240516431543143808130652053206120312032104085618460524051658054803180815021506520) = box36653_14_gram676_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x6043605240515431438031606520651053a85486648565846184a354605240516431543143808130652053206120312032104085618460524051658054803180815021506520 box36653_14_gram676_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x6043605240515431438031606520651053a85486648565846184a3546052405164315431438081306520532061203120321040856184 box36653_14_gram676_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x6043605240515431438031606520651053a85486648565846184a35460524051643154314380 box36653_14_gram676_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x6043605240515431438031606520651053a854866485 box36653_14_gram676_run24_eq (box36653_14_gram676_run32_eq))))

def box36653_14_gram676 : Tree 11 := .close 35 0x6043605240515431438031606520651053a85486648565846184a354605240516431543143808130652053206120312032104085618460524051658054803180815021506520
private theorem box36653_14_gram676_checked : box36653_14_gram676.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram674_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram676_run (by decide +kernel)

def box36653_14_gram674 : Tree 11 := .split 8 0x53a8a384648343806052652060526520 0 5 (188337404563329) box36653_14_gram675 box36653_14_gram676
private theorem box36653_14_gram674_checked : box36653_14_gram674.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram672_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram674_run box36653_14_gram674_left_eq box36653_14_gram674_right_eq box36653_14_gram675_checked box36653_14_gram676_checked

def box36653_14_gram672 : Tree 11 := .split 7 0x8130312040856483605265804380 5 8 (-77382656350752) box36653_14_gram673 box36653_14_gram674
private theorem box36653_14_gram672_checked : box36653_14_gram672.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram658_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram672_run box36653_14_gram672_left_eq box36653_14_gram672_right_eq box36653_14_gram673_checked box36653_14_gram674_checked

def box36653_14_gram658 : Tree 11 := .split 1 0x2150 0 8 (126695877778564) box36653_14_gram659 box36653_14_gram672
theorem box36653_14_gram658_checked : box36653_14_gram658.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram632_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram658_run box36653_14_gram658_left_eq box36653_14_gram658_right_eq box36653_14_gram659_checked box36653_14_gram672_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
