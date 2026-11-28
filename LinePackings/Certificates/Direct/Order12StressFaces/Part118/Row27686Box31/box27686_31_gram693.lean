module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram635_right.bind (run row27686Orientation.signs 2 0xa471a371))).map Grid.toRows)
private def box27686_31_gram693_run0 : Option (Grid 12) := box27686_31_gram693_run0Rows.map Grid.ofRows
private theorem box27686_31_gram693_run0_eq : (box27686_31_gram635_right.bind (run row27686Orientation.signs 2 0xa471a371)) = box27686_31_gram693_run0 := by decide +kernel

private theorem box27686_31_gram693_run : box27686_31_gram635_right.bind (run row27686Orientation.signs 2 0xa471a371) = box27686_31_gram693_run0 :=
  box27686_31_gram693_run0_eq

private def box27686_31_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram693_run0 0 0 3 7 (-46661407959569) false).map Grid.toRows)
private def box27686_31_gram693_left : Option (Grid 12) := box27686_31_gram693_leftRows.map Grid.ofRows
private theorem box27686_31_gram693_left_eq : splitChild? row27686Orientation.signs box27686_31_gram693_run0 0 0 3 7 (-46661407959569) false = box27686_31_gram693_left := by decide +kernel

private def box27686_31_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram693_run0 0 0 3 7 (-46661407959569) true).map Grid.toRows)
private def box27686_31_gram693_right : Option (Grid 12) := box27686_31_gram693_rightRows.map Grid.ofRows
private theorem box27686_31_gram693_right_eq : splitChild? row27686Orientation.signs box27686_31_gram693_run0 0 0 3 7 (-46661407959569) true = box27686_31_gram693_right := by decide +kernel

private def box27686_31_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram693_left.bind (run row27686Orientation.signs 5 0x71434371734143a771a3))).map Grid.toRows)
private def box27686_31_gram694_run0 : Option (Grid 12) := box27686_31_gram694_run0Rows.map Grid.ofRows
private theorem box27686_31_gram694_run0_eq : (box27686_31_gram693_left.bind (run row27686Orientation.signs 5 0x71434371734143a771a3)) = box27686_31_gram694_run0 := by decide +kernel

private theorem box27686_31_gram694_run : box27686_31_gram693_left.bind (run row27686Orientation.signs 5 0x71434371734143a771a3) = box27686_31_gram694_run0 :=
  box27686_31_gram694_run0_eq

def box27686_31_gram694 : Tree 12 := .close 5 0x71434371734143a771a3
private theorem box27686_31_gram694_checked : box27686_31_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram693_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram694_run (by decide +kernel)

private def box27686_31_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram693_right.bind (run row27686Orientation.signs 32 0x21732130321021732130321075a3217321303210217321303210217321303210217321303210217392302130321021732130321021732130321021732130327043a7703270313270))).map Grid.toRows)
private def box27686_31_gram695_run0 : Option (Grid 12) := box27686_31_gram695_run0Rows.map Grid.ofRows
private theorem box27686_31_gram695_run0_eq : (box27686_31_gram693_right.bind (run row27686Orientation.signs 32 0x21732130321021732130321075a3217321303210217321303210217321303210217321303210217392302130321021732130321021732130321021732130327043a7703270313270)) = box27686_31_gram695_run0 := by decide +kernel

private def box27686_31_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram695_run0.bind (run row27686Orientation.signs 4 0x2173213032102173))).map Grid.toRows)
private def box27686_31_gram695_run32 : Option (Grid 12) := box27686_31_gram695_run32Rows.map Grid.ofRows
private theorem box27686_31_gram695_run32_eq : (box27686_31_gram695_run0.bind (run row27686Orientation.signs 4 0x2173213032102173)) = box27686_31_gram695_run32 := by decide +kernel

private theorem box27686_31_gram695_run : box27686_31_gram693_right.bind (run row27686Orientation.signs 36 0x21732130321021732130321075a3217321303210217321303210217321303210217321303210217392302130321021732130321021732130321021732130327043a7703270313270) = box27686_31_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21732130321021732130321075a3217321303210217321303210217321303210217321303210217392302130321021732130321021732130321021732130327043a7703270313270 box27686_31_gram695_run0_eq (box27686_31_gram695_run32_eq)

private def box27686_31_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram695_run32 0 0 1 7 (-66600994648206) false).map Grid.toRows)
private def box27686_31_gram695_left : Option (Grid 12) := box27686_31_gram695_leftRows.map Grid.ofRows
private theorem box27686_31_gram695_left_eq : splitChild? row27686Orientation.signs box27686_31_gram695_run32 0 0 1 7 (-66600994648206) false = box27686_31_gram695_left := by decide +kernel

private def box27686_31_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram695_run32 0 0 1 7 (-66600994648206) true).map Grid.toRows)
private def box27686_31_gram695_right : Option (Grid 12) := box27686_31_gram695_rightRows.map Grid.ofRows
private theorem box27686_31_gram695_right_eq : splitChild? row27686Orientation.signs box27686_31_gram695_run32 0 0 1 7 (-66600994648206) true = box27686_31_gram695_right := by decide +kernel

private def box27686_31_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram695_left.bind (run row27686Orientation.signs 12 0x5273503175a3537175a353714031a173914375a1a3714371))).map Grid.toRows)
private def box27686_31_gram696_run0 : Option (Grid 12) := box27686_31_gram696_run0Rows.map Grid.ofRows
private theorem box27686_31_gram696_run0_eq : (box27686_31_gram695_left.bind (run row27686Orientation.signs 12 0x5273503175a3537175a353714031a173914375a1a3714371)) = box27686_31_gram696_run0 := by decide +kernel

private theorem box27686_31_gram696_run : box27686_31_gram695_left.bind (run row27686Orientation.signs 12 0x5273503175a3537175a353714031a173914375a1a3714371) = box27686_31_gram696_run0 :=
  box27686_31_gram696_run0_eq

private def box27686_31_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram696_run0 0 0 1 10 (136181270090984) false).map Grid.toRows)
private def box27686_31_gram696_left : Option (Grid 12) := box27686_31_gram696_leftRows.map Grid.ofRows
private theorem box27686_31_gram696_left_eq : splitChild? row27686Orientation.signs box27686_31_gram696_run0 0 0 1 10 (136181270090984) false = box27686_31_gram696_left := by decide +kernel

private def box27686_31_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram696_run0 0 0 1 10 (136181270090984) true).map Grid.toRows)
private def box27686_31_gram696_right : Option (Grid 12) := box27686_31_gram696_rightRows.map Grid.ofRows
private theorem box27686_31_gram696_right_eq : splitChild? row27686Orientation.signs box27686_31_gram696_run0 0 0 1 10 (136181270090984) true = box27686_31_gram696_right := by decide +kernel

private def box27686_31_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram696_left.bind (run row27686Orientation.signs 5 0x63209574605254a1a471))).map Grid.toRows)
private def box27686_31_gram697_run0 : Option (Grid 12) := box27686_31_gram697_run0Rows.map Grid.ofRows
private theorem box27686_31_gram697_run0_eq : (box27686_31_gram696_left.bind (run row27686Orientation.signs 5 0x63209574605254a1a471)) = box27686_31_gram697_run0 := by decide +kernel

private theorem box27686_31_gram697_run : box27686_31_gram696_left.bind (run row27686Orientation.signs 5 0x63209574605254a1a471) = box27686_31_gram697_run0 :=
  box27686_31_gram697_run0_eq

private def box27686_31_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram697_run0 0 0 3 7 (-35645170865820) false).map Grid.toRows)
private def box27686_31_gram697_left : Option (Grid 12) := box27686_31_gram697_leftRows.map Grid.ofRows
private theorem box27686_31_gram697_left_eq : splitChild? row27686Orientation.signs box27686_31_gram697_run0 0 0 3 7 (-35645170865820) false = box27686_31_gram697_left := by decide +kernel

private def box27686_31_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram697_run0 0 0 3 7 (-35645170865820) true).map Grid.toRows)
private def box27686_31_gram697_right : Option (Grid 12) := box27686_31_gram697_rightRows.map Grid.ofRows
private theorem box27686_31_gram697_right_eq : splitChild? row27686Orientation.signs box27686_31_gram697_run0 0 0 3 7 (-35645170865820) true = box27686_31_gram697_right := by decide +kernel

private def box27686_31_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram697_left.bind (run row27686Orientation.signs 20 0x7032a94091402130527321735073a03140313210a97475a32173a0737032a3715371437197317031))).map Grid.toRows)
private def box27686_31_gram698_run0 : Option (Grid 12) := box27686_31_gram698_run0Rows.map Grid.ofRows
private theorem box27686_31_gram698_run0_eq : (box27686_31_gram697_left.bind (run row27686Orientation.signs 20 0x7032a94091402130527321735073a03140313210a97475a32173a0737032a3715371437197317031)) = box27686_31_gram698_run0 := by decide +kernel

private theorem box27686_31_gram698_run : box27686_31_gram697_left.bind (run row27686Orientation.signs 20 0x7032a94091402130527321735073a03140313210a97475a32173a0737032a3715371437197317031) = box27686_31_gram698_run0 :=
  box27686_31_gram698_run0_eq

private def box27686_31_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram698_run0 0 0 1 7 (-75511242354958) false).map Grid.toRows)
private def box27686_31_gram698_left : Option (Grid 12) := box27686_31_gram698_leftRows.map Grid.ofRows
private theorem box27686_31_gram698_left_eq : splitChild? row27686Orientation.signs box27686_31_gram698_run0 0 0 1 7 (-75511242354958) false = box27686_31_gram698_left := by decide +kernel

private def box27686_31_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram698_run0 0 0 1 7 (-75511242354958) true).map Grid.toRows)
private def box27686_31_gram698_right : Option (Grid 12) := box27686_31_gram698_rightRows.map Grid.ofRows
private theorem box27686_31_gram698_right_eq : splitChild? row27686Orientation.signs box27686_31_gram698_run0 0 0 1 7 (-75511242354958) true = box27686_31_gram698_right := by decide +kernel

private def box27686_31_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram698_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_31_gram699_run0 : Option (Grid 12) := box27686_31_gram699_run0Rows.map Grid.ofRows
private theorem box27686_31_gram699_run0_eq : (box27686_31_gram698_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_31_gram699_run0 := by decide +kernel

private theorem box27686_31_gram699_run : box27686_31_gram698_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_31_gram699_run0 :=
  box27686_31_gram699_run0_eq

def box27686_31_gram699 : Tree 12 := .close 1 0x3174
private theorem box27686_31_gram699_checked : box27686_31_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram698_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram699_run (by decide +kernel)

private def box27686_31_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram698_right.bind (run row27686Orientation.signs 32 0x97539562965297405296957475a392a390a3a2735273965270325471537197419650a94091403210a974957475a392a352a390a3a973a27352732173a073974391436052a4715471a37153714371507197417341973170313210))).map Grid.toRows)
private def box27686_31_gram700_run0 : Option (Grid 12) := box27686_31_gram700_run0Rows.map Grid.ofRows
private theorem box27686_31_gram700_run0_eq : (box27686_31_gram698_right.bind (run row27686Orientation.signs 32 0x97539562965297405296957475a392a390a3a2735273965270325471537197419650a94091403210a974957475a392a352a390a3a973a27352732173a073974391436052a4715471a37153714371507197417341973170313210)) = box27686_31_gram700_run0 := by decide +kernel

private def box27686_31_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram700_run0.bind (run row27686Orientation.signs 13 0x97539562965297405296957475a392a390a3a273527396527032))).map Grid.toRows)
private def box27686_31_gram700_run32 : Option (Grid 12) := box27686_31_gram700_run32Rows.map Grid.ofRows
private theorem box27686_31_gram700_run32_eq : (box27686_31_gram700_run0.bind (run row27686Orientation.signs 13 0x97539562965297405296957475a392a390a3a273527396527032)) = box27686_31_gram700_run32 := by decide +kernel

private theorem box27686_31_gram700_run : box27686_31_gram698_right.bind (run row27686Orientation.signs 45 0x97539562965297405296957475a392a390a3a2735273965270325471537197419650a94091403210a974957475a392a352a390a3a973a27352732173a073974391436052a4715471a37153714371507197417341973170313210) = box27686_31_gram700_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x97539562965297405296957475a392a390a3a2735273965270325471537197419650a94091403210a974957475a392a352a390a3a973a27352732173a073974391436052a4715471a37153714371507197417341973170313210 box27686_31_gram700_run0_eq (box27686_31_gram700_run32_eq)

def box27686_31_gram700 : Tree 12 := .close 45 0x97539562965297405296957475a392a390a3a2735273965270325471537197419650a94091403210a974957475a392a352a390a3a973a27352732173a073974391436052a4715471a37153714371507197417341973170313210
private theorem box27686_31_gram700_checked : box27686_31_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram698_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram700_run (by decide +kernel)

def box27686_31_gram698 : Tree 12 := .split 20 0x7032a94091402130527321735073a03140313210a97475a32173a0737032a3715371437197317031 1 7 (-75511242354958) box27686_31_gram699 box27686_31_gram700
private theorem box27686_31_gram698_checked : box27686_31_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram697_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram698_run box27686_31_gram698_left_eq box27686_31_gram698_right_eq box27686_31_gram699_checked box27686_31_gram700_checked

private def box27686_31_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram697_right.bind (run row27686Orientation.signs 4 0x2173213032102173))).map Grid.toRows)
private def box27686_31_gram701_run0 : Option (Grid 12) := box27686_31_gram701_run0Rows.map Grid.ofRows
private theorem box27686_31_gram701_run0_eq : (box27686_31_gram697_right.bind (run row27686Orientation.signs 4 0x2173213032102173)) = box27686_31_gram701_run0 := by decide +kernel

private theorem box27686_31_gram701_run : box27686_31_gram697_right.bind (run row27686Orientation.signs 4 0x2173213032102173) = box27686_31_gram701_run0 :=
  box27686_31_gram701_run0_eq

private def box27686_31_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram701_run0 0 0 1 7 (-75511242354958) false).map Grid.toRows)
private def box27686_31_gram701_left : Option (Grid 12) := box27686_31_gram701_leftRows.map Grid.ofRows
private theorem box27686_31_gram701_left_eq : splitChild? row27686Orientation.signs box27686_31_gram701_run0 0 0 1 7 (-75511242354958) false = box27686_31_gram701_left := by decide +kernel

private def box27686_31_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram701_run0 0 0 1 7 (-75511242354958) true).map Grid.toRows)
private def box27686_31_gram701_right : Option (Grid 12) := box27686_31_gram701_rightRows.map Grid.ofRows
private theorem box27686_31_gram701_right_eq : splitChild? row27686Orientation.signs box27686_31_gram701_run0 0 0 1 7 (-75511242354958) true = box27686_31_gram701_right := by decide +kernel

private def box27686_31_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram701_left.bind (run row27686Orientation.signs 32 0x2130321021737632a94021309610321061a52173a65390436352605284715371503140312130321087a3849352732173a073a9539543914375a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_31_gram702_run0 : Option (Grid 12) := box27686_31_gram702_run0Rows.map Grid.ofRows
private theorem box27686_31_gram702_run0_eq : (box27686_31_gram701_left.bind (run row27686Orientation.signs 32 0x2130321021737632a94021309610321061a52173a65390436352605284715371503140312130321087a3849352732173a073a9539543914375a1a471a37153714371703121303210)) = box27686_31_gram702_run0 := by decide +kernel

private def box27686_31_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram702_run0.bind (run row27686Orientation.signs 4 0x2130321021737632))).map Grid.toRows)
private def box27686_31_gram702_run32 : Option (Grid 12) := box27686_31_gram702_run32Rows.map Grid.ofRows
private theorem box27686_31_gram702_run32_eq : (box27686_31_gram702_run0.bind (run row27686Orientation.signs 4 0x2130321021737632)) = box27686_31_gram702_run32 := by decide +kernel

private theorem box27686_31_gram702_run : box27686_31_gram701_left.bind (run row27686Orientation.signs 36 0x2130321021737632a94021309610321061a52173a65390436352605284715371503140312130321087a3849352732173a073a9539543914375a1a471a37153714371703121303210) = box27686_31_gram702_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x2130321021737632a94021309610321061a52173a65390436352605284715371503140312130321087a3849352732173a073a9539543914375a1a471a37153714371703121303210 box27686_31_gram702_run0_eq (box27686_31_gram702_run32_eq)

private def box27686_31_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram702_run32 0 0 1 10 (128121875489849) false).map Grid.toRows)
private def box27686_31_gram702_left : Option (Grid 12) := box27686_31_gram702_leftRows.map Grid.ofRows
private theorem box27686_31_gram702_left_eq : splitChild? row27686Orientation.signs box27686_31_gram702_run32 0 0 1 10 (128121875489849) false = box27686_31_gram702_left := by decide +kernel

private def box27686_31_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram702_run32 0 0 1 10 (128121875489849) true).map Grid.toRows)
private def box27686_31_gram702_right : Option (Grid 12) := box27686_31_gram702_rightRows.map Grid.ofRows
private theorem box27686_31_gram702_right_eq : splitChild? row27686Orientation.signs box27686_31_gram702_run32 0 0 1 10 (128121875489849) true = box27686_31_gram702_right := by decide +kernel

private def box27686_31_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram702_left.bind (run row27686Orientation.signs 18 0xa6758493637198407632a940849363525471a041984080a35273807387a175a1a471a031))).map Grid.toRows)
private def box27686_31_gram703_run0 : Option (Grid 12) := box27686_31_gram703_run0Rows.map Grid.ofRows
private theorem box27686_31_gram703_run0_eq : (box27686_31_gram702_left.bind (run row27686Orientation.signs 18 0xa6758493637198407632a940849363525471a041984080a35273807387a175a1a471a031)) = box27686_31_gram703_run0 := by decide +kernel

private theorem box27686_31_gram703_run : box27686_31_gram702_left.bind (run row27686Orientation.signs 18 0xa6758493637198407632a940849363525471a041984080a35273807387a175a1a471a031) = box27686_31_gram703_run0 :=
  box27686_31_gram703_run0_eq

private def box27686_31_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram703_run0 0 0 3 7 (-30137052318946) false).map Grid.toRows)
private def box27686_31_gram703_left : Option (Grid 12) := box27686_31_gram703_leftRows.map Grid.ofRows
private theorem box27686_31_gram703_left_eq : splitChild? row27686Orientation.signs box27686_31_gram703_run0 0 0 3 7 (-30137052318946) false = box27686_31_gram703_left := by decide +kernel

private def box27686_31_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram703_run0 0 0 3 7 (-30137052318946) true).map Grid.toRows)
private def box27686_31_gram703_right : Option (Grid 12) := box27686_31_gram703_rightRows.map Grid.ofRows
private theorem box27686_31_gram703_right_eq : splitChild? row27686Orientation.signs box27686_31_gram703_run0 0 0 3 7 (-30137052318946) true = box27686_31_gram703_right := by decide +kernel

private def box27686_31_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram703_left.bind (run row27686Orientation.signs 32 0x529696a5a9659265957496a392a3a6935273a9539753a653956296526352a94032105296957496a392a3a693a2735273635254715371a04197314031a9409140213032105296a675957496a375a392a3a27352732173a073a6539543904363527632a3715371437197317031))).map Grid.toRows)
private def box27686_31_gram704_run0 : Option (Grid 12) := box27686_31_gram704_run0Rows.map Grid.ofRows
private theorem box27686_31_gram704_run0_eq : (box27686_31_gram703_left.bind (run row27686Orientation.signs 32 0x529696a5a9659265957496a392a3a6935273a9539753a653956296526352a94032105296957496a392a3a693a2735273635254715371a04197314031a9409140213032105296a675957496a375a392a3a27352732173a073a6539543904363527632a3715371437197317031)) = box27686_31_gram704_run0 := by decide +kernel

private def box27686_31_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram704_run0.bind (run row27686Orientation.signs 22 0x529696a5a9659265957496a392a3a6935273a9539753a653956296526352a94032105296957496a392a3a693))).map Grid.toRows)
private def box27686_31_gram704_run32 : Option (Grid 12) := box27686_31_gram704_run32Rows.map Grid.ofRows
private theorem box27686_31_gram704_run32_eq : (box27686_31_gram704_run0.bind (run row27686Orientation.signs 22 0x529696a5a9659265957496a392a3a6935273a9539753a653956296526352a94032105296957496a392a3a693)) = box27686_31_gram704_run32 := by decide +kernel

private theorem box27686_31_gram704_run : box27686_31_gram703_left.bind (run row27686Orientation.signs 54 0x529696a5a9659265957496a392a3a6935273a9539753a653956296526352a94032105296957496a392a3a693a2735273635254715371a04197314031a9409140213032105296a675957496a375a392a3a27352732173a073a6539543904363527632a3715371437197317031) = box27686_31_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x529696a5a9659265957496a392a3a6935273a9539753a653956296526352a94032105296957496a392a3a693a2735273635254715371a04197314031a9409140213032105296a675957496a375a392a3a27352732173a073a6539543904363527632a3715371437197317031 box27686_31_gram704_run0_eq (box27686_31_gram704_run32_eq)

def box27686_31_gram704 : Tree 12 := .close 54 0x529696a5a9659265957496a392a3a6935273a9539753a653956296526352a94032105296957496a392a3a693a2735273635254715371a04197314031a9409140213032105296a675957496a375a392a3a27352732173a073a6539543904363527632a3715371437197317031
private theorem box27686_31_gram704_checked : box27686_31_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram704_run (by decide +kernel)

private def box27686_31_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram703_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a9539753956296526352321096b898b6529692a3a27352732173956296528621a9402130321086b9529661a5a67592a390a39873a2738273527381732173a653956296526352763287a19741a940914021303210957496a392a390a3a27352738173217395436352547153719731a940984091402130321087a375a390a352732173a0738073a3717031))).map Grid.toRows)
private def box27686_31_gram705_run0 : Option (Grid 12) := box27686_31_gram705_run0Rows.map Grid.ofRows
private theorem box27686_31_gram705_run0_eq : (box27686_31_gram703_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a9539753956296526352321096b898b6529692a3a27352732173956296528621a9402130321086b9529661a5a67592a390a39873a2738273527381732173a653956296526352763287a19741a940914021303210957496a392a390a3a27352738173217395436352547153719731a940984091402130321087a375a390a352732173a0738073a3717031)) = box27686_31_gram705_run0 := by decide +kernel

private def box27686_31_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram705_run0.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a9539753956296526352321096b898b6529692a3a27352732173956296528621a9402130321086b9529661a5a67592a390a39873a2738273527381732173a653956296526352763287a1))).map Grid.toRows)
private def box27686_31_gram705_run32 : Option (Grid 12) := box27686_31_gram705_run32Rows.map Grid.ofRows
private theorem box27686_31_gram705_run32_eq : (box27686_31_gram705_run0.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a9539753956296526352321096b898b6529692a3a27352732173956296528621a9402130321086b9529661a5a67592a390a39873a2738273527381732173a653956296526352763287a1)) = box27686_31_gram705_run32 := by decide +kernel

private def box27686_31_gram705_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram705_run32.bind (run row27686Orientation.signs 10 0x529696a5957492a3a693a9539753956296526352))).map Grid.toRows)
private def box27686_31_gram705_run64 : Option (Grid 12) := box27686_31_gram705_run64Rows.map Grid.ofRows
private theorem box27686_31_gram705_run64_eq : (box27686_31_gram705_run32.bind (run row27686Orientation.signs 10 0x529696a5957492a3a693a9539753956296526352)) = box27686_31_gram705_run64 := by decide +kernel

private theorem box27686_31_gram705_run : box27686_31_gram703_right.bind (run row27686Orientation.signs 74 0x529696a5957492a3a693a9539753956296526352321096b898b6529692a3a27352732173956296528621a9402130321086b9529661a5a67592a390a39873a2738273527381732173a653956296526352763287a19741a940914021303210957496a392a390a3a27352738173217395436352547153719731a940984091402130321087a375a390a352732173a0738073a3717031) = box27686_31_gram705_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x529696a5957492a3a693a9539753956296526352321096b898b6529692a3a27352732173956296528621a9402130321086b9529661a5a67592a390a39873a2738273527381732173a653956296526352763287a19741a940914021303210957496a392a390a3a27352738173217395436352547153719731a940984091402130321087a375a390a352732173a0738073a3717031 box27686_31_gram705_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x529696a5957492a3a693a9539753956296526352321096b898b6529692a3a27352732173956296528621a9402130321086b9529661a5a67592a390a39873a2738273527381732173a653956296526352763287a1 box27686_31_gram705_run32_eq (box27686_31_gram705_run64_eq))

def box27686_31_gram705 : Tree 12 := .close 74 0x529696a5957492a3a693a9539753956296526352321096b898b6529692a3a27352732173956296528621a9402130321086b9529661a5a67592a390a39873a2738273527381732173a653956296526352763287a19741a940914021303210957496a392a390a3a27352738173217395436352547153719731a940984091402130321087a375a390a352732173a0738073a3717031
private theorem box27686_31_gram705_checked : box27686_31_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram705_run (by decide +kernel)

def box27686_31_gram703 : Tree 12 := .split 18 0xa6758493637198407632a940849363525471a041984080a35273807387a175a1a471a031 3 7 (-30137052318946) box27686_31_gram704 box27686_31_gram705
private theorem box27686_31_gram703_checked : box27686_31_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram703_run box27686_31_gram703_left_eq box27686_31_gram703_right_eq box27686_31_gram704_checked box27686_31_gram705_checked

private def box27686_31_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram702_right.bind (run row27686Orientation.signs 32 0x705275325021529696a5957492a3a693a95397539562965263525041a9405296957496a392a35273a65395436352547153719741a031a940a67590a3a273527375a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram706_run0 : Option (Grid 12) := box27686_31_gram706_run0Rows.map Grid.ofRows
private theorem box27686_31_gram706_run0_eq : (box27686_31_gram702_right.bind (run row27686Orientation.signs 32 0x705275325021529696a5957492a3a693a95397539562965263525041a9405296957496a392a35273a65395436352547153719741a031a940a67590a3a273527375a1a471a371a031)) = box27686_31_gram706_run0 := by decide +kernel

private def box27686_31_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram706_run0.bind (run row27686Orientation.signs 4 0x7052753250215296))).map Grid.toRows)
private def box27686_31_gram706_run32 : Option (Grid 12) := box27686_31_gram706_run32Rows.map Grid.ofRows
private theorem box27686_31_gram706_run32_eq : (box27686_31_gram706_run0.bind (run row27686Orientation.signs 4 0x7052753250215296)) = box27686_31_gram706_run32 := by decide +kernel

private theorem box27686_31_gram706_run : box27686_31_gram702_right.bind (run row27686Orientation.signs 36 0x705275325021529696a5957492a3a693a95397539562965263525041a9405296957496a392a35273a65395436352547153719741a031a940a67590a3a273527375a1a471a371a031) = box27686_31_gram706_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x705275325021529696a5957492a3a693a95397539562965263525041a9405296957496a392a35273a65395436352547153719741a031a940a67590a3a273527375a1a471a371a031 box27686_31_gram706_run0_eq (box27686_31_gram706_run32_eq)

def box27686_31_gram706 : Tree 12 := .close 36 0x705275325021529696a5957492a3a693a95397539562965263525041a9405296957496a392a35273a65395436352547153719741a031a940a67590a3a273527375a1a471a371a031
private theorem box27686_31_gram706_checked : box27686_31_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram702_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram706_run (by decide +kernel)

def box27686_31_gram702 : Tree 12 := .split 36 0x2130321021737632a94021309610321061a52173a65390436352605284715371503140312130321087a3849352732173a073a9539543914375a1a471a37153714371703121303210 1 10 (128121875489849) box27686_31_gram703 box27686_31_gram706
private theorem box27686_31_gram702_checked : box27686_31_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram701_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram702_run box27686_31_gram702_left_eq box27686_31_gram702_right_eq box27686_31_gram703_checked box27686_31_gram706_checked

private def box27686_31_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram701_right.bind (run row27686Orientation.signs 32 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a94098402130321061a5957496a375a390a38493a2732173a6539543635296715471537197416321a940984091402130321061a5a67575a390a380a38493527321739853a6537653954363528571847154715371a0314031a94021303210a97487a375a3849352732173a07380739143703287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_31_gram707_run0 : Option (Grid 12) := box27686_31_gram707_run0Rows.map Grid.ofRows
private theorem box27686_31_gram707_run0_eq : (box27686_31_gram701_right.bind (run row27686Orientation.signs 32 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a94098402130321061a5957496a375a390a38493a2732173a6539543635296715471537197416321a940984091402130321061a5a67575a390a380a38493527321739853a6537653954363528571847154715371a0314031a94021303210a97487a375a3849352732173a07380739143703287a175a1a471a37153714371703121303210)) = box27686_31_gram707_run0 := by decide +kernel

private def box27686_31_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram707_run0.bind (run row27686Orientation.signs 32 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a94098402130321061a5957496a375a390a38493a2732173a6539543635296715471537197416321a940984091402130321061a5a67575a390a380a38493527321739853))).map Grid.toRows)
private def box27686_31_gram707_run32 : Option (Grid 12) := box27686_31_gram707_run32Rows.map Grid.ofRows
private theorem box27686_31_gram707_run32_eq : (box27686_31_gram707_run0.bind (run row27686Orientation.signs 32 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a94098402130321061a5957496a375a390a38493a2732173a6539543635296715471537197416321a940984091402130321061a5a67575a390a380a38493527321739853)) = box27686_31_gram707_run32 := by decide +kernel

private def box27686_31_gram707_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram707_run32.bind (run row27686Orientation.signs 32 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a9409840))).map Grid.toRows)
private def box27686_31_gram707_run64 : Option (Grid 12) := box27686_31_gram707_run64Rows.map Grid.ofRows
private theorem box27686_31_gram707_run64_eq : (box27686_31_gram707_run32.bind (run row27686Orientation.signs 32 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a9409840)) = box27686_31_gram707_run64 := by decide +kernel

private def box27686_31_gram707_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram707_run64.bind (run row27686Orientation.signs 32 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a27352732173))).map Grid.toRows)
private def box27686_31_gram707_run96 : Option (Grid 12) := box27686_31_gram707_run96Rows.map Grid.ofRows
private theorem box27686_31_gram707_run96_eq : (box27686_31_gram707_run64.bind (run row27686Orientation.signs 32 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a27352732173)) = box27686_31_gram707_run96 := by decide +kernel

private def box27686_31_gram707_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram707_run96.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_31_gram707_run128 : Option (Grid 12) := box27686_31_gram707_run128Rows.map Grid.ofRows
private theorem box27686_31_gram707_run128_eq : (box27686_31_gram707_run96.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_31_gram707_run128 := by decide +kernel

private theorem box27686_31_gram707_run : box27686_31_gram701_right.bind (run row27686Orientation.signs 129 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a94098402130321061a5957496a375a390a38493a2732173a6539543635296715471537197416321a940984091402130321061a5a67575a390a380a38493527321739853a6537653954363528571847154715371a0314031a94021303210a97487a375a3849352732173a07380739143703287a175a1a471a37153714371703121303210) = box27686_31_gram707_run128 :=
  run_from_eq row27686Orientation.signs 32 97 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a94098402130321061a5957496a375a390a38493a2732173a6539543635296715471537197416321a940984091402130321061a5a67575a390a380a38493527321739853a6537653954363528571847154715371a0314031a94021303210a97487a375a3849352732173a07380739143703287a175a1a471a37153714371703121303210 box27686_31_gram707_run0_eq (run_from_eq row27686Orientation.signs 32 65 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a94098402130321061a5957496a375a390a38493a2732173a6539543635296715471537197416321a940984091402130321061a5a67575a390a380a38493527321739853 box27686_31_gram707_run32_eq (run_from_eq row27686Orientation.signs 32 33 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a9409840 box27686_31_gram707_run64_eq (run_from_eq row27686Orientation.signs 32 1 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a27352732173 box27686_31_gram707_run96_eq (box27686_31_gram707_run128_eq))))

private def box27686_31_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram707_run128 0 0 1 10 (128121875489849) false).map Grid.toRows)
private def box27686_31_gram707_left : Option (Grid 12) := box27686_31_gram707_leftRows.map Grid.ofRows
private theorem box27686_31_gram707_left_eq : splitChild? row27686Orientation.signs box27686_31_gram707_run128 0 0 1 10 (128121875489849) false = box27686_31_gram707_left := by decide +kernel

private def box27686_31_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram707_run128 0 0 1 10 (128121875489849) true).map Grid.toRows)
private def box27686_31_gram707_right : Option (Grid 12) := box27686_31_gram707_rightRows.map Grid.ofRows
private theorem box27686_31_gram707_right_eq : splitChild? row27686Orientation.signs box27686_31_gram707_run128 0 0 1 10 (128121875489849) true = box27686_31_gram707_right := by decide +kernel

private def box27686_31_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram707_left.bind (run row27686Orientation.signs 32 0x9562965296b898b65296957492a3a953975395629652862186b998b661a596a392a3a693a27382735273a953954395629652635254715371a62186216321a9409840321086b998b661a592a380a38493a2738273527321738073a653954395629652635287a175a154a1a471a031a621862121303210))).map Grid.toRows)
private def box27686_31_gram708_run0 : Option (Grid 12) := box27686_31_gram708_run0Rows.map Grid.ofRows
private theorem box27686_31_gram708_run0_eq : (box27686_31_gram707_left.bind (run row27686Orientation.signs 32 0x9562965296b898b65296957492a3a953975395629652862186b998b661a596a392a3a693a27382735273a953954395629652635254715371a62186216321a9409840321086b998b661a592a380a38493a2738273527321738073a653954395629652635287a175a154a1a471a031a621862121303210)) = box27686_31_gram708_run0 := by decide +kernel

private def box27686_31_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram708_run0.bind (run row27686Orientation.signs 27 0x9562965296b898b65296957492a3a953975395629652862186b998b661a596a392a3a693a27382735273a95395439562965263525471))).map Grid.toRows)
private def box27686_31_gram708_run32 : Option (Grid 12) := box27686_31_gram708_run32Rows.map Grid.ofRows
private theorem box27686_31_gram708_run32_eq : (box27686_31_gram708_run0.bind (run row27686Orientation.signs 27 0x9562965296b898b65296957492a3a953975395629652862186b998b661a596a392a3a693a27382735273a95395439562965263525471)) = box27686_31_gram708_run32 := by decide +kernel

private theorem box27686_31_gram708_run : box27686_31_gram707_left.bind (run row27686Orientation.signs 59 0x9562965296b898b65296957492a3a953975395629652862186b998b661a596a392a3a693a27382735273a953954395629652635254715371a62186216321a9409840321086b998b661a592a380a38493a2738273527321738073a653954395629652635287a175a154a1a471a031a621862121303210) = box27686_31_gram708_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9562965296b898b65296957492a3a953975395629652862186b998b661a596a392a3a693a27382735273a953954395629652635254715371a62186216321a9409840321086b998b661a592a380a38493a2738273527321738073a653954395629652635287a175a154a1a471a031a621862121303210 box27686_31_gram708_run0_eq (box27686_31_gram708_run32_eq)

def box27686_31_gram708 : Tree 12 := .close 59 0x9562965296b898b65296957492a3a953975395629652862186b998b661a596a392a3a693a27382735273a953954395629652635254715371a62186216321a9409840321086b998b661a592a380a38493a2738273527321738073a653954395629652635287a175a154a1a471a031a621862121303210
private theorem box27686_31_gram708_checked : box27686_31_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram707_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram708_run (by decide +kernel)

private def box27686_31_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram707_right.bind (run row27686Orientation.signs 11 0x92659574975395629652547192a3a273527375a1a371))).map Grid.toRows)
private def box27686_31_gram709_run0 : Option (Grid 12) := box27686_31_gram709_run0Rows.map Grid.ofRows
private theorem box27686_31_gram709_run0_eq : (box27686_31_gram707_right.bind (run row27686Orientation.signs 11 0x92659574975395629652547192a3a273527375a1a371)) = box27686_31_gram709_run0 := by decide +kernel

private theorem box27686_31_gram709_run : box27686_31_gram707_right.bind (run row27686Orientation.signs 11 0x92659574975395629652547192a3a273527375a1a371) = box27686_31_gram709_run0 :=
  box27686_31_gram709_run0_eq

def box27686_31_gram709 : Tree 12 := .close 11 0x92659574975395629652547192a3a273527375a1a371
private theorem box27686_31_gram709_checked : box27686_31_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram707_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram709_run (by decide +kernel)

def box27686_31_gram707 : Tree 12 := .split 129 0x86b998b661a592a395629652a6218621a94098402130321086b998b661a592a390a38493a273827352732173a653956296526352321086b998b692a3a2735273217395629652a6218621a94098402130321086b961a592a390a38493a273827352732173a6539562965263522130321075a392a3a273527321735371a621a94098402130321061a5957496a375a390a38493a2732173a6539543635296715471537197416321a940984091402130321061a5a67575a390a380a38493527321739853a6537653954363528571847154715371a0314031a94021303210a97487a375a3849352732173a07380739143703287a175a1a471a37153714371703121303210 1 10 (128121875489849) box27686_31_gram708 box27686_31_gram709
private theorem box27686_31_gram707_checked : box27686_31_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram707_run box27686_31_gram707_left_eq box27686_31_gram707_right_eq box27686_31_gram708_checked box27686_31_gram709_checked

def box27686_31_gram701 : Tree 12 := .split 4 0x2173213032102173 1 7 (-75511242354958) box27686_31_gram702 box27686_31_gram707
private theorem box27686_31_gram701_checked : box27686_31_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram697_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram701_run box27686_31_gram701_left_eq box27686_31_gram701_right_eq box27686_31_gram702_checked box27686_31_gram707_checked

def box27686_31_gram697 : Tree 12 := .split 5 0x63209574605254a1a471 3 7 (-35645170865820) box27686_31_gram698 box27686_31_gram701
private theorem box27686_31_gram697_checked : box27686_31_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram696_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram697_run box27686_31_gram697_left_eq box27686_31_gram697_right_eq box27686_31_gram698_checked box27686_31_gram701_checked

private def box27686_31_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram696_right.bind (run row27686Orientation.signs 32 0x549395629652529692a3a27352739543956296525471962192a032a09650a940914021309610321061a5957475a390a350a3a2735273a0735073a653954391436352605275a173a1a4715471a3715371437197419731a0317031a9409140213063203210957471a390a3a9835273a1732173a073605275a154a173a1a471a371a931a031))).map Grid.toRows)
private def box27686_31_gram710_run0 : Option (Grid 12) := box27686_31_gram710_run0Rows.map Grid.ofRows
private theorem box27686_31_gram710_run0_eq : (box27686_31_gram696_right.bind (run row27686Orientation.signs 32 0x549395629652529692a3a27352739543956296525471962192a032a09650a940914021309610321061a5957475a390a350a3a2735273a0735073a653954391436352605275a173a1a4715471a3715371437197419731a0317031a9409140213063203210957471a390a3a9835273a1732173a073605275a154a173a1a471a371a931a031)) = box27686_31_gram710_run0 := by decide +kernel

private def box27686_31_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram710_run0.bind (run row27686Orientation.signs 32 0x549395629652529692a3a27352739543956296525471962192a032a09650a940914021309610321061a5957475a390a350a3a2735273a0735073a6539543914363526052))).map Grid.toRows)
private def box27686_31_gram710_run32 : Option (Grid 12) := box27686_31_gram710_run32Rows.map Grid.ofRows
private theorem box27686_31_gram710_run32_eq : (box27686_31_gram710_run0.bind (run row27686Orientation.signs 32 0x549395629652529692a3a27352739543956296525471962192a032a09650a940914021309610321061a5957475a390a350a3a2735273a0735073a6539543914363526052)) = box27686_31_gram710_run32 := by decide +kernel

private def box27686_31_gram710_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram710_run32.bind (run row27686Orientation.signs 2 0x54939562))).map Grid.toRows)
private def box27686_31_gram710_run64 : Option (Grid 12) := box27686_31_gram710_run64Rows.map Grid.ofRows
private theorem box27686_31_gram710_run64_eq : (box27686_31_gram710_run32.bind (run row27686Orientation.signs 2 0x54939562)) = box27686_31_gram710_run64 := by decide +kernel

private theorem box27686_31_gram710_run : box27686_31_gram696_right.bind (run row27686Orientation.signs 66 0x549395629652529692a3a27352739543956296525471962192a032a09650a940914021309610321061a5957475a390a350a3a2735273a0735073a653954391436352605275a173a1a4715471a3715371437197419731a0317031a9409140213063203210957471a390a3a9835273a1732173a073605275a154a173a1a471a371a931a031) = box27686_31_gram710_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x549395629652529692a3a27352739543956296525471962192a032a09650a940914021309610321061a5957475a390a350a3a2735273a0735073a653954391436352605275a173a1a4715471a3715371437197419731a0317031a9409140213063203210957471a390a3a9835273a1732173a073605275a154a173a1a471a371a931a031 box27686_31_gram710_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x549395629652529692a3a27352739543956296525471962192a032a09650a940914021309610321061a5957475a390a350a3a2735273a0735073a6539543914363526052 box27686_31_gram710_run32_eq (box27686_31_gram710_run64_eq))

def box27686_31_gram710 : Tree 12 := .close 66 0x549395629652529692a3a27352739543956296525471962192a032a09650a940914021309610321061a5957475a390a350a3a2735273a0735073a653954391436352605275a173a1a4715471a3715371437197419731a0317031a9409140213063203210957471a390a3a9835273a1732173a073605275a154a173a1a471a371a931a031
private theorem box27686_31_gram710_checked : box27686_31_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram696_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram710_run (by decide +kernel)

def box27686_31_gram696 : Tree 12 := .split 12 0x5273503175a3537175a353714031a173914375a1a3714371 1 10 (136181270090984) box27686_31_gram697 box27686_31_gram710
private theorem box27686_31_gram696_checked : box27686_31_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram695_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram696_run box27686_31_gram696_left_eq box27686_31_gram696_right_eq box27686_31_gram697_checked box27686_31_gram710_checked

private def box27686_31_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram695_right.bind (run row27686Orientation.signs 32 0x529696a392a352a3a273a953a6539543637263525471a371537143713271762173212130321061a5a974957475a352a3a2735273a17321739753a6539543635271325471a37153714371327173216321213063203210957475a352a3a2735273217371325371327173212130321075a32173a371537132717651973121303210))).map Grid.toRows)
private def box27686_31_gram711_run0 : Option (Grid 12) := box27686_31_gram711_run0Rows.map Grid.ofRows
private theorem box27686_31_gram711_run0_eq : (box27686_31_gram695_right.bind (run row27686Orientation.signs 32 0x529696a392a352a3a273a953a6539543637263525471a371537143713271762173212130321061a5a974957475a352a3a2735273a17321739753a6539543635271325471a37153714371327173216321213063203210957475a352a3a2735273217371325371327173212130321075a32173a371537132717651973121303210)) = box27686_31_gram711_run0 := by decide +kernel

private def box27686_31_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram711_run0.bind (run row27686Orientation.signs 32 0x529696a392a352a3a273a953a6539543637263525471a371537143713271762173212130321061a5a974957475a352a3a2735273a17321739753a65395436352))).map Grid.toRows)
private def box27686_31_gram711_run32 : Option (Grid 12) := box27686_31_gram711_run32Rows.map Grid.ofRows
private theorem box27686_31_gram711_run32_eq : (box27686_31_gram711_run0.bind (run row27686Orientation.signs 32 0x529696a392a352a3a273a953a6539543637263525471a371537143713271762173212130321061a5a974957475a352a3a2735273a17321739753a65395436352)) = box27686_31_gram711_run32 := by decide +kernel

private theorem box27686_31_gram711_run : box27686_31_gram695_right.bind (run row27686Orientation.signs 64 0x529696a392a352a3a273a953a6539543637263525471a371537143713271762173212130321061a5a974957475a352a3a2735273a17321739753a6539543635271325471a37153714371327173216321213063203210957475a352a3a2735273217371325371327173212130321075a32173a371537132717651973121303210) = box27686_31_gram711_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x529696a392a352a3a273a953a6539543637263525471a371537143713271762173212130321061a5a974957475a352a3a2735273a17321739753a6539543635271325471a37153714371327173216321213063203210957475a352a3a2735273217371325371327173212130321075a32173a371537132717651973121303210 box27686_31_gram711_run0_eq (box27686_31_gram711_run32_eq)

def box27686_31_gram711 : Tree 12 := .close 64 0x529696a392a352a3a273a953a6539543637263525471a371537143713271762173212130321061a5a974957475a352a3a2735273a17321739753a6539543635271325471a37153714371327173216321213063203210957475a352a3a2735273217371325371327173212130321075a32173a371537132717651973121303210
private theorem box27686_31_gram711_checked : box27686_31_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram695_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram711_run (by decide +kernel)

def box27686_31_gram695 : Tree 12 := .split 36 0x21732130321021732130321075a3217321303210217321303210217321303210217321303210217392302130321021732130321021732130321021732130327043a7703270313270 1 7 (-66600994648206) box27686_31_gram696 box27686_31_gram711
private theorem box27686_31_gram695_checked : box27686_31_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram693_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram695_run box27686_31_gram695_left_eq box27686_31_gram695_right_eq box27686_31_gram696_checked box27686_31_gram711_checked

def box27686_31_gram693 : Tree 12 := .split 2 0xa471a371 3 7 (-46661407959569) box27686_31_gram694 box27686_31_gram695
theorem box27686_31_gram693_checked : box27686_31_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram693_run box27686_31_gram693_left_eq box27686_31_gram693_right_eq box27686_31_gram694_checked box27686_31_gram695_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
