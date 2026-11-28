module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_13_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram582_right.bind (run row36653Orientation.signs 3 0x408340516083))).map Grid.toRows)
private def box36653_13_gram674_run0 : Option (Grid 11) := box36653_13_gram674_run0Rows.map Grid.ofRows
private theorem box36653_13_gram674_run0_eq : (box36653_13_gram582_right.bind (run row36653Orientation.signs 3 0x408340516083)) = box36653_13_gram674_run0 := by decide +kernel

private theorem box36653_13_gram674_run : box36653_13_gram582_right.bind (run row36653Orientation.signs 3 0x408340516083) = box36653_13_gram674_run0 :=
  box36653_13_gram674_run0_eq

private def box36653_13_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram674_run0 0 0 5 8 (-51702171059240) false).map Grid.toRows)
private def box36653_13_gram674_left : Option (Grid 11) := box36653_13_gram674_leftRows.map Grid.ofRows
private theorem box36653_13_gram674_left_eq : splitChild? row36653Orientation.signs box36653_13_gram674_run0 0 0 5 8 (-51702171059240) false = box36653_13_gram674_left := by decide +kernel

private def box36653_13_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram674_run0 0 0 5 8 (-51702171059240) true).map Grid.toRows)
private def box36653_13_gram674_right : Option (Grid 11) := box36653_13_gram674_rightRows.map Grid.ofRows
private theorem box36653_13_gram674_right_eq : splitChild? row36653Orientation.signs box36653_13_gram674_run0 0 0 5 8 (-51702171059240) true = box36653_13_gram674_right := by decide +kernel

private def box36653_13_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram674_left.bind (run row36653Orientation.signs 7 0x6052326065206052652060526580))).map Grid.toRows)
private def box36653_13_gram675_run0 : Option (Grid 11) := box36653_13_gram675_run0Rows.map Grid.ofRows
private theorem box36653_13_gram675_run0_eq : (box36653_13_gram674_left.bind (run row36653Orientation.signs 7 0x6052326065206052652060526580)) = box36653_13_gram675_run0 := by decide +kernel

private theorem box36653_13_gram675_run : box36653_13_gram674_left.bind (run row36653Orientation.signs 7 0x6052326065206052652060526580) = box36653_13_gram675_run0 :=
  box36653_13_gram675_run0_eq

private def box36653_13_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram675_run0 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram675_left : Option (Grid 11) := box36653_13_gram675_leftRows.map Grid.ofRows
private theorem box36653_13_gram675_left_eq : splitChild? row36653Orientation.signs box36653_13_gram675_run0 0 0 0 5 (175480232555112) false = box36653_13_gram675_left := by decide +kernel

private def box36653_13_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram675_run0 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram675_right : Option (Grid 11) := box36653_13_gram675_rightRows.map Grid.ofRows
private theorem box36653_13_gram675_right_eq : splitChild? row36653Orientation.signs box36653_13_gram675_run0 0 0 0 5 (175480232555112) true = box36653_13_gram675_right := by decide +kernel

private def box36653_13_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram675_left.bind (run row36653Orientation.signs 8 0x61206184408360524380643081306520312040836052405143803260652054104083605243802150))).map Grid.toRows)
private def box36653_13_gram676_run0 : Option (Grid 11) := box36653_13_gram676_run0Rows.map Grid.ofRows
private theorem box36653_13_gram676_run0_eq : (box36653_13_gram675_left.bind (run row36653Orientation.signs 8 0x61206184408360524380643081306520312040836052405143803260652054104083605243802150)) = box36653_13_gram676_run0 := by decide +kernel

private def box36653_13_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram676_run0.bind (run row36653Orientation.signs 8 0x612061844083605243806430813065203120408360524051))).map Grid.toRows)
private def box36653_13_gram676_run8 : Option (Grid 11) := box36653_13_gram676_run8Rows.map Grid.ofRows
private theorem box36653_13_gram676_run8_eq : (box36653_13_gram676_run0.bind (run row36653Orientation.signs 8 0x612061844083605243806430813065203120408360524051)) = box36653_13_gram676_run8 := by decide +kernel

private def box36653_13_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram676_run8.bind (run row36653Orientation.signs 4 0x6120618440836052))).map Grid.toRows)
private def box36653_13_gram676_run16 : Option (Grid 11) := box36653_13_gram676_run16Rows.map Grid.ofRows
private theorem box36653_13_gram676_run16_eq : (box36653_13_gram676_run8.bind (run row36653Orientation.signs 4 0x6120618440836052)) = box36653_13_gram676_run16 := by decide +kernel

private theorem box36653_13_gram676_run : box36653_13_gram675_left.bind (run row36653Orientation.signs 20 0x61206184408360524380643081306520312040836052405143803260652054104083605243802150) = box36653_13_gram676_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x61206184408360524380643081306520312040836052405143803260652054104083605243802150 box36653_13_gram676_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x612061844083605243806430813065203120408360524051 box36653_13_gram676_run8_eq (box36653_13_gram676_run16_eq))

private def box36653_13_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram676_run16 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram676_left : Option (Grid 11) := box36653_13_gram676_leftRows.map Grid.ofRows
private theorem box36653_13_gram676_left_eq : splitChild? row36653Orientation.signs box36653_13_gram676_run16 0 0 0 8 (175480232555112) false = box36653_13_gram676_left := by decide +kernel

private def box36653_13_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram676_run16 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram676_right : Option (Grid 11) := box36653_13_gram676_rightRows.map Grid.ofRows
private theorem box36653_13_gram676_right_eq : splitChild? row36653Orientation.signs box36653_13_gram676_run16 0 0 0 8 (175480232555112) true = box36653_13_gram676_right := by decide +kernel

private def box36653_13_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram676_left.bind (run row36653Orientation.signs 8 0x652065106143605243803160652065104063614360523160651061436431438031808150))).map Grid.toRows)
private def box36653_13_gram677_run0 : Option (Grid 11) := box36653_13_gram677_run0Rows.map Grid.ofRows
private theorem box36653_13_gram677_run0_eq : (box36653_13_gram676_left.bind (run row36653Orientation.signs 8 0x652065106143605243803160652065104063614360523160651061436431438031808150)) = box36653_13_gram677_run0 := by decide +kernel

private def box36653_13_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram677_run0.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040636143))).map Grid.toRows)
private def box36653_13_gram677_run8 : Option (Grid 11) := box36653_13_gram677_run8Rows.map Grid.ofRows
private theorem box36653_13_gram677_run8_eq : (box36653_13_gram677_run0.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040636143)) = box36653_13_gram677_run8 := by decide +kernel

private def box36653_13_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram677_run8.bind (run row36653Orientation.signs 2 0x65206510))).map Grid.toRows)
private def box36653_13_gram677_run16 : Option (Grid 11) := box36653_13_gram677_run16Rows.map Grid.ofRows
private theorem box36653_13_gram677_run16_eq : (box36653_13_gram677_run8.bind (run row36653Orientation.signs 2 0x65206510)) = box36653_13_gram677_run16 := by decide +kernel

private theorem box36653_13_gram677_run : box36653_13_gram676_left.bind (run row36653Orientation.signs 18 0x652065106143605243803160652065104063614360523160651061436431438031808150) = box36653_13_gram677_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x652065106143605243803160652065104063614360523160651061436431438031808150 box36653_13_gram677_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6520651061436052438031606520651040636143 box36653_13_gram677_run8_eq (box36653_13_gram677_run16_eq))

def box36653_13_gram677 : Tree 11 := .close 18 0x652065106143605243803160652065104063614360523160651061436431438031808150
private theorem box36653_13_gram677_checked : box36653_13_gram677.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram676_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram677_run (by decide +kernel)

private def box36653_13_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram676_right.bind (run row36653Orientation.signs 8 0x60416120618440636052643165804380318081508130))).map Grid.toRows)
private def box36653_13_gram678_run0 : Option (Grid 11) := box36653_13_gram678_run0Rows.map Grid.ofRows
private theorem box36653_13_gram678_run0_eq : (box36653_13_gram676_right.bind (run row36653Orientation.signs 8 0x60416120618440636052643165804380318081508130)) = box36653_13_gram678_run0 := by decide +kernel

private def box36653_13_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram678_run0.bind (run row36653Orientation.signs 3 0x604161206184))).map Grid.toRows)
private def box36653_13_gram678_run8 : Option (Grid 11) := box36653_13_gram678_run8Rows.map Grid.ofRows
private theorem box36653_13_gram678_run8_eq : (box36653_13_gram678_run0.bind (run row36653Orientation.signs 3 0x604161206184)) = box36653_13_gram678_run8 := by decide +kernel

private theorem box36653_13_gram678_run : box36653_13_gram676_right.bind (run row36653Orientation.signs 11 0x60416120618440636052643165804380318081508130) = box36653_13_gram678_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60416120618440636052643165804380318081508130 box36653_13_gram678_run0_eq (box36653_13_gram678_run8_eq)

def box36653_13_gram678 : Tree 11 := .close 11 0x60416120618440636052643165804380318081508130
private theorem box36653_13_gram678_checked : box36653_13_gram678.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram676_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram678_run (by decide +kernel)

def box36653_13_gram676 : Tree 11 := .split 20 0x61206184408360524380643081306520312040836052405143803260652054104083605243802150 0 8 (175480232555112) box36653_13_gram677 box36653_13_gram678
private theorem box36653_13_gram676_checked : box36653_13_gram676.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram675_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram676_run box36653_13_gram676_left_eq box36653_13_gram676_right_eq box36653_13_gram677_checked box36653_13_gram678_checked

private def box36653_13_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram675_right.bind (run row36653Orientation.signs 8 0x64314360316061406430612040856052405154314380536031606520651053a854866184a35464538052605240514380536082608130652061203120541040856052405165802150652053205410))).map Grid.toRows)
private def box36653_13_gram679_run0 : Option (Grid 11) := box36653_13_gram679_run0Rows.map Grid.ofRows
private theorem box36653_13_gram679_run0_eq : (box36653_13_gram675_right.bind (run row36653Orientation.signs 8 0x64314360316061406430612040856052405154314380536031606520651053a854866184a35464538052605240514380536082608130652061203120541040856052405165802150652053205410)) = box36653_13_gram679_run0 := by decide +kernel

private def box36653_13_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram679_run0.bind (run row36653Orientation.signs 8 0x64314360316061406430612040856052405154314380536031606520651053a854866184a354645380526052405143805360826081306520612031205410))).map Grid.toRows)
private def box36653_13_gram679_run8 : Option (Grid 11) := box36653_13_gram679_run8Rows.map Grid.ofRows
private theorem box36653_13_gram679_run8_eq : (box36653_13_gram679_run0.bind (run row36653Orientation.signs 8 0x64314360316061406430612040856052405154314380536031606520651053a854866184a354645380526052405143805360826081306520612031205410)) = box36653_13_gram679_run8 := by decide +kernel

private def box36653_13_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram679_run8.bind (run row36653Orientation.signs 8 0x64314360316061406430612040856052405154314380536031606520651053a854866184a3546453805260524051))).map Grid.toRows)
private def box36653_13_gram679_run16 : Option (Grid 11) := box36653_13_gram679_run16Rows.map Grid.ofRows
private theorem box36653_13_gram679_run16_eq : (box36653_13_gram679_run8.bind (run row36653Orientation.signs 8 0x64314360316061406430612040856052405154314380536031606520651053a854866184a3546453805260524051)) = box36653_13_gram679_run16 := by decide +kernel

private def box36653_13_gram679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram679_run16.bind (run row36653Orientation.signs 8 0x643143603160614064306120408560524051543143805360316065206510))).map Grid.toRows)
private def box36653_13_gram679_run24 : Option (Grid 11) := box36653_13_gram679_run24Rows.map Grid.ofRows
private theorem box36653_13_gram679_run24_eq : (box36653_13_gram679_run16.bind (run row36653Orientation.signs 8 0x643143603160614064306120408560524051543143805360316065206510)) = box36653_13_gram679_run24 := by decide +kernel

private def box36653_13_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram679_run24.bind (run row36653Orientation.signs 7 0x6431436031606140643061204085))).map Grid.toRows)
private def box36653_13_gram679_run32 : Option (Grid 11) := box36653_13_gram679_run32Rows.map Grid.ofRows
private theorem box36653_13_gram679_run32_eq : (box36653_13_gram679_run24.bind (run row36653Orientation.signs 7 0x6431436031606140643061204085)) = box36653_13_gram679_run32 := by decide +kernel

private theorem box36653_13_gram679_run : box36653_13_gram675_right.bind (run row36653Orientation.signs 39 0x64314360316061406430612040856052405154314380536031606520651053a854866184a35464538052605240514380536082608130652061203120541040856052405165802150652053205410) = box36653_13_gram679_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x64314360316061406430612040856052405154314380536031606520651053a854866184a35464538052605240514380536082608130652061203120541040856052405165802150652053205410 box36653_13_gram679_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x64314360316061406430612040856052405154314380536031606520651053a854866184a354645380526052405143805360826081306520612031205410 box36653_13_gram679_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x64314360316061406430612040856052405154314380536031606520651053a854866184a3546453805260524051 box36653_13_gram679_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x643143603160614064306120408560524051543143805360316065206510 box36653_13_gram679_run24_eq (box36653_13_gram679_run32_eq))))

def box36653_13_gram679 : Tree 11 := .close 39 0x64314360316061406430612040856052405154314380536031606520651053a854866184a35464538052605240514380536082608130652061203120541040856052405165802150652053205410
private theorem box36653_13_gram679_checked : box36653_13_gram679.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram675_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram679_run (by decide +kernel)

def box36653_13_gram675 : Tree 11 := .split 7 0x6052326065206052652060526580 0 5 (175480232555112) box36653_13_gram676 box36653_13_gram679
private theorem box36653_13_gram675_checked : box36653_13_gram675.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram674_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram675_run box36653_13_gram675_left_eq box36653_13_gram675_right_eq box36653_13_gram676_checked box36653_13_gram679_checked

private theorem box36653_13_gram680_run : box36653_13_gram674_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram674_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram674_right

private def box36653_13_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram674_right 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram680_left : Option (Grid 11) := box36653_13_gram680_leftRows.map Grid.ofRows
private theorem box36653_13_gram680_left_eq : splitChild? row36653Orientation.signs box36653_13_gram674_right 0 0 0 5 (175480232555112) false = box36653_13_gram680_left := by decide +kernel

private def box36653_13_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram674_right 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram680_right : Option (Grid 11) := box36653_13_gram680_rightRows.map Grid.ofRows
private theorem box36653_13_gram680_right_eq : splitChild? row36653Orientation.signs box36653_13_gram674_right 0 0 0 5 (175480232555112) true = box36653_13_gram680_right := by decide +kernel

private def box36653_13_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram680_left.bind (run row36653Orientation.signs 5 0x61203120405121505410))).map Grid.toRows)
private def box36653_13_gram681_run0 : Option (Grid 11) := box36653_13_gram681_run0Rows.map Grid.ofRows
private theorem box36653_13_gram681_run0_eq : (box36653_13_gram680_left.bind (run row36653Orientation.signs 5 0x61203120405121505410)) = box36653_13_gram681_run0 := by decide +kernel

private theorem box36653_13_gram681_run : box36653_13_gram680_left.bind (run row36653Orientation.signs 5 0x61203120405121505410) = box36653_13_gram681_run0 :=
  box36653_13_gram681_run0_eq

private def box36653_13_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram681_run0 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram681_left : Option (Grid 11) := box36653_13_gram681_leftRows.map Grid.ofRows
private theorem box36653_13_gram681_left_eq : splitChild? row36653Orientation.signs box36653_13_gram681_run0 0 0 0 8 (175480232555112) false = box36653_13_gram681_left := by decide +kernel

private def box36653_13_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram681_run0 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram681_right : Option (Grid 11) := box36653_13_gram681_rightRows.map Grid.ofRows
private theorem box36653_13_gram681_right_eq : splitChild? row36653Orientation.signs box36653_13_gram681_run0 0 0 0 8 (175480232555112) true = box36653_13_gram681_right := by decide +kernel

private def box36653_13_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram681_left.bind (run row36653Orientation.signs 8 0x6043605243614051634154314360316061206510614360523160652065106052658465436143643153804380534054106184408365824051643143808230532054103210618464834083438031808130))).map Grid.toRows)
private def box36653_13_gram682_run0 : Option (Grid 11) := box36653_13_gram682_run0Rows.map Grid.ofRows
private theorem box36653_13_gram682_run0_eq : (box36653_13_gram681_left.bind (run row36653Orientation.signs 8 0x6043605243614051634154314360316061206510614360523160652065106052658465436143643153804380534054106184408365824051643143808230532054103210618464834083438031808130)) = box36653_13_gram682_run0 := by decide +kernel

private def box36653_13_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram682_run0.bind (run row36653Orientation.signs 8 0x60436052436140516341543143603160612065106143605231606520651060526584654361436431538043805340541061844083658240516431438082305320))).map Grid.toRows)
private def box36653_13_gram682_run8 : Option (Grid 11) := box36653_13_gram682_run8Rows.map Grid.ofRows
private theorem box36653_13_gram682_run8_eq : (box36653_13_gram682_run0.bind (run row36653Orientation.signs 8 0x60436052436140516341543143603160612065106143605231606520651060526584654361436431538043805340541061844083658240516431438082305320)) = box36653_13_gram682_run8 := by decide +kernel

private def box36653_13_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram682_run8.bind (run row36653Orientation.signs 8 0x604360524361405163415431436031606120651061436052316065206510605265846543614364315380438053405410))).map Grid.toRows)
private def box36653_13_gram682_run16 : Option (Grid 11) := box36653_13_gram682_run16Rows.map Grid.ofRows
private theorem box36653_13_gram682_run16_eq : (box36653_13_gram682_run8.bind (run row36653Orientation.signs 8 0x604360524361405163415431436031606120651061436052316065206510605265846543614364315380438053405410)) = box36653_13_gram682_run16 := by decide +kernel

private def box36653_13_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram682_run16.bind (run row36653Orientation.signs 8 0x6043605243614051634154314360316061206510614360523160652065106052))).map Grid.toRows)
private def box36653_13_gram682_run24 : Option (Grid 11) := box36653_13_gram682_run24Rows.map Grid.ofRows
private theorem box36653_13_gram682_run24_eq : (box36653_13_gram682_run16.bind (run row36653Orientation.signs 8 0x6043605243614051634154314360316061206510614360523160652065106052)) = box36653_13_gram682_run24 := by decide +kernel

private def box36653_13_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram682_run24.bind (run row36653Orientation.signs 8 0x60436052436140516341543143603160))).map Grid.toRows)
private def box36653_13_gram682_run32 : Option (Grid 11) := box36653_13_gram682_run32Rows.map Grid.ofRows
private theorem box36653_13_gram682_run32_eq : (box36653_13_gram682_run24.bind (run row36653Orientation.signs 8 0x60436052436140516341543143603160)) = box36653_13_gram682_run32 := by decide +kernel

private theorem box36653_13_gram682_run : box36653_13_gram681_left.bind (run row36653Orientation.signs 40 0x6043605243614051634154314360316061206510614360523160652065106052658465436143643153804380534054106184408365824051643143808230532054103210618464834083438031808130) = box36653_13_gram682_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x6043605243614051634154314360316061206510614360523160652065106052658465436143643153804380534054106184408365824051643143808230532054103210618464834083438031808130 box36653_13_gram682_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x60436052436140516341543143603160612065106143605231606520651060526584654361436431538043805340541061844083658240516431438082305320 box36653_13_gram682_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x604360524361405163415431436031606120651061436052316065206510605265846543614364315380438053405410 box36653_13_gram682_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x6043605243614051634154314360316061206510614360523160652065106052 box36653_13_gram682_run24_eq (box36653_13_gram682_run32_eq))))

def box36653_13_gram682 : Tree 11 := .close 40 0x6043605243614051634154314360316061206510614360523160652065106052658465436143643153804380534054106184408365824051643143808230532054103210618464834083438031808130
private theorem box36653_13_gram682_checked : box36653_13_gram682.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram681_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram682_run (by decide +kernel)

private def box36653_13_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram681_right.bind (run row36653Orientation.signs 8 0x6051653131606520614360523160438553a46584a35461436431438053606520532061205410321061846483608340836580438031808130))).map Grid.toRows)
private def box36653_13_gram683_run0 : Option (Grid 11) := box36653_13_gram683_run0Rows.map Grid.ofRows
private theorem box36653_13_gram683_run0_eq : (box36653_13_gram681_right.bind (run row36653Orientation.signs 8 0x6051653131606520614360523160438553a46584a35461436431438053606520532061205410321061846483608340836580438031808130)) = box36653_13_gram683_run0 := by decide +kernel

private def box36653_13_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram683_run0.bind (run row36653Orientation.signs 8 0x6051653131606520614360523160438553a46584a354614364314380536065205320612054103210))).map Grid.toRows)
private def box36653_13_gram683_run8 : Option (Grid 11) := box36653_13_gram683_run8Rows.map Grid.ofRows
private theorem box36653_13_gram683_run8_eq : (box36653_13_gram683_run0.bind (run row36653Orientation.signs 8 0x6051653131606520614360523160438553a46584a354614364314380536065205320612054103210)) = box36653_13_gram683_run8 := by decide +kernel

private def box36653_13_gram683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram683_run8.bind (run row36653Orientation.signs 8 0x6051653131606520614360523160438553a46584a3546143))).map Grid.toRows)
private def box36653_13_gram683_run16 : Option (Grid 11) := box36653_13_gram683_run16Rows.map Grid.ofRows
private theorem box36653_13_gram683_run16_eq : (box36653_13_gram683_run8.bind (run row36653Orientation.signs 8 0x6051653131606520614360523160438553a46584a3546143)) = box36653_13_gram683_run16 := by decide +kernel

private def box36653_13_gram683_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram683_run16.bind (run row36653Orientation.signs 4 0x6051653131606520))).map Grid.toRows)
private def box36653_13_gram683_run24 : Option (Grid 11) := box36653_13_gram683_run24Rows.map Grid.ofRows
private theorem box36653_13_gram683_run24_eq : (box36653_13_gram683_run16.bind (run row36653Orientation.signs 4 0x6051653131606520)) = box36653_13_gram683_run24 := by decide +kernel

private theorem box36653_13_gram683_run : box36653_13_gram681_right.bind (run row36653Orientation.signs 28 0x6051653131606520614360523160438553a46584a35461436431438053606520532061205410321061846483608340836580438031808130) = box36653_13_gram683_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6051653131606520614360523160438553a46584a35461436431438053606520532061205410321061846483608340836580438031808130 box36653_13_gram683_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6051653131606520614360523160438553a46584a354614364314380536065205320612054103210 box36653_13_gram683_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6051653131606520614360523160438553a46584a3546143 box36653_13_gram683_run16_eq (box36653_13_gram683_run24_eq)))

def box36653_13_gram683 : Tree 11 := .close 28 0x6051653131606520614360523160438553a46584a35461436431438053606520532061205410321061846483608340836580438031808130
private theorem box36653_13_gram683_checked : box36653_13_gram683.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram681_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram683_run (by decide +kernel)

def box36653_13_gram681 : Tree 11 := .split 5 0x61203120405121505410 0 8 (175480232555112) box36653_13_gram682 box36653_13_gram683
private theorem box36653_13_gram681_checked : box36653_13_gram681.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram680_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram681_run box36653_13_gram681_left_eq box36653_13_gram681_right_eq box36653_13_gram682_checked box36653_13_gram683_checked

private def box36653_13_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram680_right.bind (run row36653Orientation.signs 8 0x4385618453406430541043854083405153405410438540515320541032104083438031808130612031204051215065205410))).map Grid.toRows)
private def box36653_13_gram684_run0 : Option (Grid 11) := box36653_13_gram684_run0Rows.map Grid.ofRows
private theorem box36653_13_gram684_run0_eq : (box36653_13_gram680_right.bind (run row36653Orientation.signs 8 0x4385618453406430541043854083405153405410438540515320541032104083438031808130612031204051215065205410)) = box36653_13_gram684_run0 := by decide +kernel

private def box36653_13_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram684_run0.bind (run row36653Orientation.signs 8 0x43856184534064305410438540834051534054104385405153205410321040834380))).map Grid.toRows)
private def box36653_13_gram684_run8 : Option (Grid 11) := box36653_13_gram684_run8Rows.map Grid.ofRows
private theorem box36653_13_gram684_run8_eq : (box36653_13_gram684_run0.bind (run row36653Orientation.signs 8 0x43856184534064305410438540834051534054104385405153205410321040834380)) = box36653_13_gram684_run8 := by decide +kernel

private def box36653_13_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram684_run8.bind (run row36653Orientation.signs 8 0x438561845340643054104385408340515340))).map Grid.toRows)
private def box36653_13_gram684_run16 : Option (Grid 11) := box36653_13_gram684_run16Rows.map Grid.ofRows
private theorem box36653_13_gram684_run16_eq : (box36653_13_gram684_run8.bind (run row36653Orientation.signs 8 0x438561845340643054104385408340515340)) = box36653_13_gram684_run16 := by decide +kernel

private def box36653_13_gram684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram684_run16.bind (run row36653Orientation.signs 1 0x4385))).map Grid.toRows)
private def box36653_13_gram684_run24 : Option (Grid 11) := box36653_13_gram684_run24Rows.map Grid.ofRows
private theorem box36653_13_gram684_run24_eq : (box36653_13_gram684_run16.bind (run row36653Orientation.signs 1 0x4385)) = box36653_13_gram684_run24 := by decide +kernel

private theorem box36653_13_gram684_run : box36653_13_gram680_right.bind (run row36653Orientation.signs 25 0x4385618453406430541043854083405153405410438540515320541032104083438031808130612031204051215065205410) = box36653_13_gram684_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4385618453406430541043854083405153405410438540515320541032104083438031808130612031204051215065205410 box36653_13_gram684_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x43856184534064305410438540834051534054104385405153205410321040834380 box36653_13_gram684_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x438561845340643054104385408340515340 box36653_13_gram684_run16_eq (box36653_13_gram684_run24_eq)))

private def box36653_13_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram684_run24 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram684_left : Option (Grid 11) := box36653_13_gram684_leftRows.map Grid.ofRows
private theorem box36653_13_gram684_left_eq : splitChild? row36653Orientation.signs box36653_13_gram684_run24 0 0 0 8 (175480232555112) false = box36653_13_gram684_left := by decide +kernel

private def box36653_13_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram684_run24 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram684_right : Option (Grid 11) := box36653_13_gram684_rightRows.map Grid.ofRows
private theorem box36653_13_gram684_right_eq : splitChild? row36653Orientation.signs box36653_13_gram684_run24 0 0 0 8 (175480232555112) true = box36653_13_gram684_right := by decide +kernel

private def box36653_13_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram684_left.bind (run row36653Orientation.signs 8 0x504154864063605265206510614360526431438065846184408365436431438031806430))).map Grid.toRows)
private def box36653_13_gram685_run0 : Option (Grid 11) := box36653_13_gram685_run0Rows.map Grid.ofRows
private theorem box36653_13_gram685_run0_eq : (box36653_13_gram684_left.bind (run row36653Orientation.signs 8 0x504154864063605265206510614360526431438065846184408365436431438031806430)) = box36653_13_gram685_run0 := by decide +kernel

private def box36653_13_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram685_run0.bind (run row36653Orientation.signs 8 0x5041548640636052652065106143605264314380))).map Grid.toRows)
private def box36653_13_gram685_run8 : Option (Grid 11) := box36653_13_gram685_run8Rows.map Grid.ofRows
private theorem box36653_13_gram685_run8_eq : (box36653_13_gram685_run0.bind (run row36653Orientation.signs 8 0x5041548640636052652065106143605264314380)) = box36653_13_gram685_run8 := by decide +kernel

private def box36653_13_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram685_run8.bind (run row36653Orientation.signs 2 0x50415486))).map Grid.toRows)
private def box36653_13_gram685_run16 : Option (Grid 11) := box36653_13_gram685_run16Rows.map Grid.ofRows
private theorem box36653_13_gram685_run16_eq : (box36653_13_gram685_run8.bind (run row36653Orientation.signs 2 0x50415486)) = box36653_13_gram685_run16 := by decide +kernel

private theorem box36653_13_gram685_run : box36653_13_gram684_left.bind (run row36653Orientation.signs 18 0x504154864063605265206510614360526431438065846184408365436431438031806430) = box36653_13_gram685_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x504154864063605265206510614360526431438065846184408365436431438031806430 box36653_13_gram685_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5041548640636052652065106143605264314380 box36653_13_gram685_run8_eq (box36653_13_gram685_run16_eq))

def box36653_13_gram685 : Tree 11 := .close 18 0x504154864063605265206510614360526431438065846184408365436431438031806430
private theorem box36653_13_gram685_checked : box36653_13_gram685.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram684_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram685_run (by decide +kernel)

private def box36653_13_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram684_right.bind (run row36653Orientation.signs 8 0x50415486648564306520408360526580))).map Grid.toRows)
private def box36653_13_gram686_run0 : Option (Grid 11) := box36653_13_gram686_run0Rows.map Grid.ofRows
private theorem box36653_13_gram686_run0_eq : (box36653_13_gram684_right.bind (run row36653Orientation.signs 8 0x50415486648564306520408360526580)) = box36653_13_gram686_run0 := by decide +kernel

private theorem box36653_13_gram686_run : box36653_13_gram684_right.bind (run row36653Orientation.signs 8 0x50415486648564306520408360526580) = box36653_13_gram686_run0 :=
  box36653_13_gram686_run0_eq

def box36653_13_gram686 : Tree 11 := .close 8 0x50415486648564306520408360526580
private theorem box36653_13_gram686_checked : box36653_13_gram686.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram684_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram686_run (by decide +kernel)

def box36653_13_gram684 : Tree 11 := .split 25 0x4385618453406430541043854083405153405410438540515320541032104083438031808130612031204051215065205410 0 8 (175480232555112) box36653_13_gram685 box36653_13_gram686
private theorem box36653_13_gram684_checked : box36653_13_gram684.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram680_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram684_run box36653_13_gram684_left_eq box36653_13_gram684_right_eq box36653_13_gram685_checked box36653_13_gram686_checked

def box36653_13_gram680 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram681 box36653_13_gram684
private theorem box36653_13_gram680_checked : box36653_13_gram680.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram674_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram680_run box36653_13_gram680_left_eq box36653_13_gram680_right_eq box36653_13_gram681_checked box36653_13_gram684_checked

def box36653_13_gram674 : Tree 11 := .split 3 0x408340516083 5 8 (-51702171059240) box36653_13_gram675 box36653_13_gram680
theorem box36653_13_gram674_checked : box36653_13_gram674.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram582_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram674_run box36653_13_gram674_left_eq box36653_13_gram674_right_eq box36653_13_gram675_checked box36653_13_gram680_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
