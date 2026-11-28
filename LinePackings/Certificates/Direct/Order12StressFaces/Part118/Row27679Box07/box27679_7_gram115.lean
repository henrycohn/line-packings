module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram114_left.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_7_gram115_run0 : Option (Grid 12) := box27679_7_gram115_run0Rows.map Grid.ofRows
private theorem box27679_7_gram115_run0_eq : (box27679_7_gram114_left.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_7_gram115_run0 := by decide +kernel

private theorem box27679_7_gram115_run : box27679_7_gram114_left.bind (run row27679Orientation.signs 2 0x70317341) = box27679_7_gram115_run0 :=
  box27679_7_gram115_run0_eq

private def box27679_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram115_run0 0 0 3 4 (156515704521614) false).map Grid.toRows)
private def box27679_7_gram115_left : Option (Grid 12) := box27679_7_gram115_leftRows.map Grid.ofRows
private theorem box27679_7_gram115_left_eq : splitChild? row27679Orientation.signs box27679_7_gram115_run0 0 0 3 4 (156515704521614) false = box27679_7_gram115_left := by decide +kernel

private def box27679_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram115_run0 0 0 3 4 (156515704521614) true).map Grid.toRows)
private def box27679_7_gram115_right : Option (Grid 12) := box27679_7_gram115_rightRows.map Grid.ofRows
private theorem box27679_7_gram115_right_eq : splitChild? row27679Orientation.signs box27679_7_gram115_run0 0 0 3 4 (156515704521614) true = box27679_7_gram115_right := by decide +kernel

private def box27679_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram115_left.bind (run row27679Orientation.signs 4 0x7653914390434031))).map Grid.toRows)
private def box27679_7_gram116_run0 : Option (Grid 12) := box27679_7_gram116_run0Rows.map Grid.ofRows
private theorem box27679_7_gram116_run0_eq : (box27679_7_gram115_left.bind (run row27679Orientation.signs 4 0x7653914390434031)) = box27679_7_gram116_run0 := by decide +kernel

private theorem box27679_7_gram116_run : box27679_7_gram115_left.bind (run row27679Orientation.signs 4 0x7653914390434031) = box27679_7_gram116_run0 :=
  box27679_7_gram116_run0_eq

private def box27679_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram116_run0 0 0 1 7 (-90101998085155) false).map Grid.toRows)
private def box27679_7_gram116_left : Option (Grid 12) := box27679_7_gram116_leftRows.map Grid.ofRows
private theorem box27679_7_gram116_left_eq : splitChild? row27679Orientation.signs box27679_7_gram116_run0 0 0 1 7 (-90101998085155) false = box27679_7_gram116_left := by decide +kernel

private def box27679_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram116_run0 0 0 1 7 (-90101998085155) true).map Grid.toRows)
private def box27679_7_gram116_right : Option (Grid 12) := box27679_7_gram116_rightRows.map Grid.ofRows
private theorem box27679_7_gram116_right_eq : splitChild? row27679Orientation.signs box27679_7_gram116_run0 0 0 1 7 (-90101998085155) true = box27679_7_gram116_right := by decide +kernel

private def box27679_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram116_left.bind (run row27679Orientation.signs 13 0xa132a387a897a397217398713270974081738271974173417041))).map Grid.toRows)
private def box27679_7_gram117_run0 : Option (Grid 12) := box27679_7_gram117_run0Rows.map Grid.ofRows
private theorem box27679_7_gram117_run0_eq : (box27679_7_gram116_left.bind (run row27679Orientation.signs 13 0xa132a387a897a397217398713270974081738271974173417041)) = box27679_7_gram117_run0 := by decide +kernel

private theorem box27679_7_gram117_run : box27679_7_gram116_left.bind (run row27679Orientation.signs 13 0xa132a387a897a397217398713270974081738271974173417041) = box27679_7_gram117_run0 :=
  box27679_7_gram117_run0_eq

private def box27679_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram117_run0 0 0 3 4 (151492937934378) false).map Grid.toRows)
private def box27679_7_gram117_left : Option (Grid 12) := box27679_7_gram117_leftRows.map Grid.ofRows
private theorem box27679_7_gram117_left_eq : splitChild? row27679Orientation.signs box27679_7_gram117_run0 0 0 3 4 (151492937934378) false = box27679_7_gram117_left := by decide +kernel

private def box27679_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram117_run0 0 0 3 4 (151492937934378) true).map Grid.toRows)
private def box27679_7_gram117_right : Option (Grid 12) := box27679_7_gram117_rightRows.map Grid.ofRows
private theorem box27679_7_gram117_right_eq : splitChild? row27679Orientation.signs box27679_7_gram117_run0 0 0 3 4 (151492937934378) true = box27679_7_gram117_right := by decide +kernel

private def box27679_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram117_left.bind (run row27679Orientation.signs 32 0x217575a352a3a273a3527532a3715271a2515341a387a187529621a5a895a17575a3857352737532957185715471534185a7a387a1877596529675a3957154719270a897a397a38775a352a38193a97398737563763298719741a8213270a397a387827381732173984391439043734170414031))).map Grid.toRows)
private def box27679_7_gram118_run0 : Option (Grid 12) := box27679_7_gram118_run0Rows.map Grid.ofRows
private theorem box27679_7_gram118_run0_eq : (box27679_7_gram117_left.bind (run row27679Orientation.signs 32 0x217575a352a3a273a3527532a3715271a2515341a387a187529621a5a895a17575a3857352737532957185715471534185a7a387a1877596529675a3957154719270a897a397a38775a352a38193a97398737563763298719741a8213270a397a387827381732173984391439043734170414031)) = box27679_7_gram118_run0 := by decide +kernel

private def box27679_7_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram118_run0.bind (run row27679Orientation.signs 26 0x217575a352a3a273a3527532a3715271a2515341a387a187529621a5a895a17575a3857352737532957185715471534185a7a387))).map Grid.toRows)
private def box27679_7_gram118_run32 : Option (Grid 12) := box27679_7_gram118_run32Rows.map Grid.ofRows
private theorem box27679_7_gram118_run32_eq : (box27679_7_gram118_run0.bind (run row27679Orientation.signs 26 0x217575a352a3a273a3527532a3715271a2515341a387a187529621a5a895a17575a3857352737532957185715471534185a7a387)) = box27679_7_gram118_run32 := by decide +kernel

private theorem box27679_7_gram118_run : box27679_7_gram117_left.bind (run row27679Orientation.signs 58 0x217575a352a3a273a3527532a3715271a2515341a387a187529621a5a895a17575a3857352737532957185715471534185a7a387a1877596529675a3957154719270a897a397a38775a352a38193a97398737563763298719741a8213270a397a387827381732173984391439043734170414031) = box27679_7_gram118_run32 :=
  run_from_eq row27679Orientation.signs 32 26 0x217575a352a3a273a3527532a3715271a2515341a387a187529621a5a895a17575a3857352737532957185715471534185a7a387a1877596529675a3957154719270a897a397a38775a352a38193a97398737563763298719741a8213270a397a387827381732173984391439043734170414031 box27679_7_gram118_run0_eq (box27679_7_gram118_run32_eq)

def box27679_7_gram118 : Tree 12 := .close 58 0x217575a352a3a273a3527532a3715271a2515341a387a187529621a5a895a17575a3857352737532957185715471534185a7a387a1877596529675a3957154719270a897a397a38775a352a38193a97398737563763298719741a8213270a397a387827381732173984391439043734170414031
private theorem box27679_7_gram118_checked : box27679_7_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram117_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram118_run (by decide +kernel)

private def box27679_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram117_right.bind (run row27679Orientation.signs 32 0x21a5217575a352a3a273a173a3527532a371a341a490a387a1875296a895a17575a352737532a13295718571a9b0927085a7a897a397a09775965296b08475a376329871957184719741b490927032709740a387a087b08475a38193b083a9738173807375639843914390438043734170414031))).map Grid.toRows)
private def box27679_7_gram119_run0 : Option (Grid 12) := box27679_7_gram119_run0Rows.map Grid.ofRows
private theorem box27679_7_gram119_run0_eq : (box27679_7_gram117_right.bind (run row27679Orientation.signs 32 0x21a5217575a352a3a273a173a3527532a371a341a490a387a1875296a895a17575a352737532a13295718571a9b0927085a7a897a397a09775965296b08475a376329871957184719741b490927032709740a387a087b08475a38193b083a9738173807375639843914390438043734170414031)) = box27679_7_gram119_run0 := by decide +kernel

private def box27679_7_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram119_run0.bind (run row27679Orientation.signs 26 0x21a5217575a352a3a273a173a3527532a371a341a490a387a1875296a895a17575a352737532a13295718571a9b0927085a7a897))).map Grid.toRows)
private def box27679_7_gram119_run32 : Option (Grid 12) := box27679_7_gram119_run32Rows.map Grid.ofRows
private theorem box27679_7_gram119_run32_eq : (box27679_7_gram119_run0.bind (run row27679Orientation.signs 26 0x21a5217575a352a3a273a173a3527532a371a341a490a387a1875296a895a17575a352737532a13295718571a9b0927085a7a897)) = box27679_7_gram119_run32 := by decide +kernel

private theorem box27679_7_gram119_run : box27679_7_gram117_right.bind (run row27679Orientation.signs 58 0x21a5217575a352a3a273a173a3527532a371a341a490a387a1875296a895a17575a352737532a13295718571a9b0927085a7a897a397a09775965296b08475a376329871957184719741b490927032709740a387a087b08475a38193b083a9738173807375639843914390438043734170414031) = box27679_7_gram119_run32 :=
  run_from_eq row27679Orientation.signs 32 26 0x21a5217575a352a3a273a173a3527532a371a341a490a387a1875296a895a17575a352737532a13295718571a9b0927085a7a897a397a09775965296b08475a376329871957184719741b490927032709740a387a087b08475a38193b083a9738173807375639843914390438043734170414031 box27679_7_gram119_run0_eq (box27679_7_gram119_run32_eq)

def box27679_7_gram119 : Tree 12 := .close 58 0x21a5217575a352a3a273a173a3527532a371a341a490a387a1875296a895a17575a352737532a13295718571a9b0927085a7a897a397a09775965296b08475a376329871957184719741b490927032709740a387a087b08475a38193b083a9738173807375639843914390438043734170414031
private theorem box27679_7_gram119_checked : box27679_7_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram117_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram119_run (by decide +kernel)

def box27679_7_gram117 : Tree 12 := .split 13 0xa132a387a897a397217398713270974081738271974173417041 3 4 (151492937934378) box27679_7_gram118 box27679_7_gram119
private theorem box27679_7_gram117_checked : box27679_7_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram116_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram117_run box27679_7_gram117_left_eq box27679_7_gram117_right_eq box27679_7_gram118_checked box27679_7_gram119_checked

private def box27679_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram116_right.bind (run row27679Orientation.signs 6 0xa387a897a397987197417341))).map Grid.toRows)
private def box27679_7_gram120_run0 : Option (Grid 12) := box27679_7_gram120_run0Rows.map Grid.ofRows
private theorem box27679_7_gram120_run0_eq : (box27679_7_gram116_right.bind (run row27679Orientation.signs 6 0xa387a897a397987197417341)) = box27679_7_gram120_run0 := by decide +kernel

private theorem box27679_7_gram120_run : box27679_7_gram116_right.bind (run row27679Orientation.signs 6 0xa387a897a397987197417341) = box27679_7_gram120_run0 :=
  box27679_7_gram120_run0_eq

private def box27679_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram120_run0 0 0 3 4 (151492937934378) false).map Grid.toRows)
private def box27679_7_gram120_left : Option (Grid 12) := box27679_7_gram120_leftRows.map Grid.ofRows
private theorem box27679_7_gram120_left_eq : splitChild? row27679Orientation.signs box27679_7_gram120_run0 0 0 3 4 (151492937934378) false = box27679_7_gram120_left := by decide +kernel

private def box27679_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram120_run0 0 0 3 4 (151492937934378) true).map Grid.toRows)
private def box27679_7_gram120_right : Option (Grid 12) := box27679_7_gram120_rightRows.map Grid.ofRows
private theorem box27679_7_gram120_right_eq : splitChild? row27679Orientation.signs box27679_7_gram120_run0 0 0 3 4 (151492937934378) true = box27679_7_gram120_right := by decide +kernel

private def box27679_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram120_left.bind (run row27679Orientation.signs 32 0x32a7a387a3753275a26575a352a3a673a273a653a352a371a851534185a7a387a18775965296a16575a3a673a1329571857154719270a897a397619775a352a3987321737632987197413270a397a387817391439043734170414031))).map Grid.toRows)
private def box27679_7_gram121_run0 : Option (Grid 12) := box27679_7_gram121_run0Rows.map Grid.ofRows
private theorem box27679_7_gram121_run0_eq : (box27679_7_gram120_left.bind (run row27679Orientation.signs 32 0x32a7a387a3753275a26575a352a3a673a273a653a352a371a851534185a7a387a18775965296a16575a3a673a1329571857154719270a897a397619775a352a3987321737632987197413270a397a387817391439043734170414031)) = box27679_7_gram121_run0 := by decide +kernel

private def box27679_7_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram121_run0.bind (run row27679Orientation.signs 14 0x32a7a387a3753275a26575a352a3a673a273a653a352a371a8515341))).map Grid.toRows)
private def box27679_7_gram121_run32 : Option (Grid 12) := box27679_7_gram121_run32Rows.map Grid.ofRows
private theorem box27679_7_gram121_run32_eq : (box27679_7_gram121_run0.bind (run row27679Orientation.signs 14 0x32a7a387a3753275a26575a352a3a673a273a653a352a371a8515341)) = box27679_7_gram121_run32 := by decide +kernel

private theorem box27679_7_gram121_run : box27679_7_gram120_left.bind (run row27679Orientation.signs 46 0x32a7a387a3753275a26575a352a3a673a273a653a352a371a851534185a7a387a18775965296a16575a3a673a1329571857154719270a897a397619775a352a3987321737632987197413270a397a387817391439043734170414031) = box27679_7_gram121_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x32a7a387a3753275a26575a352a3a673a273a653a352a371a851534185a7a387a18775965296a16575a3a673a1329571857154719270a897a397619775a352a3987321737632987197413270a397a387817391439043734170414031 box27679_7_gram121_run0_eq (box27679_7_gram121_run32_eq)

def box27679_7_gram121 : Tree 12 := .close 46 0x32a7a387a3753275a26575a352a3a673a273a653a352a371a851534185a7a387a18775965296a16575a3a673a1329571857154719270a897a397619775a352a3987321737632987197413270a397a387817391439043734170414031
private theorem box27679_7_gram121_checked : box27679_7_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram120_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram121_run (by decide +kernel)

private def box27679_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram120_right.bind (run row27679Orientation.signs 32 0x719661a5976575a3a673a1739571a371a387a187a895a16575a3a673a1329571857185a7a897a3976197759675a3a973217376329871957197413270a38775a38173756398439143734170414031))).map Grid.toRows)
private def box27679_7_gram122_run0 : Option (Grid 12) := box27679_7_gram122_run0Rows.map Grid.ofRows
private theorem box27679_7_gram122_run0_eq : (box27679_7_gram120_right.bind (run row27679Orientation.signs 32 0x719661a5976575a3a673a1739571a371a387a187a895a16575a3a673a1329571857185a7a897a3976197759675a3a973217376329871957197413270a38775a38173756398439143734170414031)) = box27679_7_gram122_run0 := by decide +kernel

private def box27679_7_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram122_run0.bind (run row27679Orientation.signs 7 0x719661a5976575a3a673a1739571))).map Grid.toRows)
private def box27679_7_gram122_run32 : Option (Grid 12) := box27679_7_gram122_run32Rows.map Grid.ofRows
private theorem box27679_7_gram122_run32_eq : (box27679_7_gram122_run0.bind (run row27679Orientation.signs 7 0x719661a5976575a3a673a1739571)) = box27679_7_gram122_run32 := by decide +kernel

private theorem box27679_7_gram122_run : box27679_7_gram120_right.bind (run row27679Orientation.signs 39 0x719661a5976575a3a673a1739571a371a387a187a895a16575a3a673a1329571857185a7a897a3976197759675a3a973217376329871957197413270a38775a38173756398439143734170414031) = box27679_7_gram122_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x719661a5976575a3a673a1739571a371a387a187a895a16575a3a673a1329571857185a7a897a3976197759675a3a973217376329871957197413270a38775a38173756398439143734170414031 box27679_7_gram122_run0_eq (box27679_7_gram122_run32_eq)

def box27679_7_gram122 : Tree 12 := .close 39 0x719661a5976575a3a673a1739571a371a387a187a895a16575a3a673a1329571857185a7a897a3976197759675a3a973217376329871957197413270a38775a38173756398439143734170414031
private theorem box27679_7_gram122_checked : box27679_7_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram120_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram122_run (by decide +kernel)

def box27679_7_gram120 : Tree 12 := .split 6 0xa387a897a397987197417341 3 4 (151492937934378) box27679_7_gram121 box27679_7_gram122
private theorem box27679_7_gram120_checked : box27679_7_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram116_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram120_run box27679_7_gram120_left_eq box27679_7_gram120_right_eq box27679_7_gram121_checked box27679_7_gram122_checked

def box27679_7_gram116 : Tree 12 := .split 4 0x7653914390434031 1 7 (-90101998085155) box27679_7_gram117 box27679_7_gram120
private theorem box27679_7_gram116_checked : box27679_7_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram115_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram116_run box27679_7_gram116_left_eq box27679_7_gram116_right_eq box27679_7_gram117_checked box27679_7_gram120_checked

private def box27679_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram115_right.bind (run row27679Orientation.signs 8 0x98319140b38481939843914390434031))).map Grid.toRows)
private def box27679_7_gram123_run0 : Option (Grid 12) := box27679_7_gram123_run0Rows.map Grid.ofRows
private theorem box27679_7_gram123_run0_eq : (box27679_7_gram115_right.bind (run row27679Orientation.signs 8 0x98319140b38481939843914390434031)) = box27679_7_gram123_run0 := by decide +kernel

private theorem box27679_7_gram123_run : box27679_7_gram115_right.bind (run row27679Orientation.signs 8 0x98319140b38481939843914390434031) = box27679_7_gram123_run0 :=
  box27679_7_gram123_run0_eq

private def box27679_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram123_run0 0 0 1 7 (-90101998085155) false).map Grid.toRows)
private def box27679_7_gram123_left : Option (Grid 12) := box27679_7_gram123_leftRows.map Grid.ofRows
private theorem box27679_7_gram123_left_eq : splitChild? row27679Orientation.signs box27679_7_gram123_run0 0 0 1 7 (-90101998085155) false = box27679_7_gram123_left := by decide +kernel

private def box27679_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram123_run0 0 0 1 7 (-90101998085155) true).map Grid.toRows)
private def box27679_7_gram123_right : Option (Grid 12) := box27679_7_gram123_rightRows.map Grid.ofRows
private theorem box27679_7_gram123_right_eq : splitChild? row27679Orientation.signs box27679_7_gram123_run0 0 0 1 7 (-90101998085155) true = box27679_7_gram123_right := by decide +kernel

private def box27679_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram123_left.bind (run row27679Orientation.signs 5 0x9740a897547197417041))).map Grid.toRows)
private def box27679_7_gram124_run0 : Option (Grid 12) := box27679_7_gram124_run0Rows.map Grid.ofRows
private theorem box27679_7_gram124_run0_eq : (box27679_7_gram123_left.bind (run row27679Orientation.signs 5 0x9740a897547197417041)) = box27679_7_gram124_run0 := by decide +kernel

private theorem box27679_7_gram124_run : box27679_7_gram123_left.bind (run row27679Orientation.signs 5 0x9740a897547197417041) = box27679_7_gram124_run0 :=
  box27679_7_gram124_run0_eq

private def box27679_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram124_run0 0 0 3 4 (161538471108850) false).map Grid.toRows)
private def box27679_7_gram124_left : Option (Grid 12) := box27679_7_gram124_leftRows.map Grid.ofRows
private theorem box27679_7_gram124_left_eq : splitChild? row27679Orientation.signs box27679_7_gram124_run0 0 0 3 4 (161538471108850) false = box27679_7_gram124_left := by decide +kernel

private def box27679_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram124_run0 0 0 3 4 (161538471108850) true).map Grid.toRows)
private def box27679_7_gram124_right : Option (Grid 12) := box27679_7_gram124_rightRows.map Grid.ofRows
private theorem box27679_7_gram124_right_eq : splitChild? row27679Orientation.signs box27679_7_gram124_run0 0 0 3 4 (161538471108850) true = box27679_7_gram124_right := by decide +kernel

private def box27679_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram124_left.bind (run row27679Orientation.signs 32 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3a973a673a173a0737532957185715471a371b49085a7a3875296a175a365b08475a3a673527375329571a821b490a3875296a365a165b08475a3a6735273a1329571b4909270a897a3976197b08475a382732173756376329871847182719741b4903270a397a387a087b1938193b08380739843914390438043734170414031))).map Grid.toRows)
private def box27679_7_gram125_run0 : Option (Grid 12) := box27679_7_gram125_run0Rows.map Grid.ofRows
private theorem box27679_7_gram125_run0_eq : (box27679_7_gram124_left.bind (run row27679Orientation.signs 32 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3a973a673a173a0737532957185715471a371b49085a7a3875296a175a365b08475a3a673527375329571a821b490a3875296a365a165b08475a3a6735273a1329571b4909270a897a3976197b08475a382732173756376329871847182719741b4903270a397a387a087b1938193b08380739843914390438043734170414031)) = box27679_7_gram125_run0 := by decide +kernel

private def box27679_7_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram125_run0.bind (run row27679Orientation.signs 32 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3a973a673a173a0737532957185715471a371b49085a7a3875296a175a365b08475a3a673527375329571a821b490a3875296a365a165b08475a3a6735273a132))).map Grid.toRows)
private def box27679_7_gram125_run32 : Option (Grid 12) := box27679_7_gram125_run32Rows.map Grid.ofRows
private theorem box27679_7_gram125_run32_eq : (box27679_7_gram125_run0.bind (run row27679Orientation.signs 32 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3a973a673a173a0737532957185715471a371b49085a7a3875296a175a365b08475a3a673527375329571a821b490a3875296a365a165b08475a3a6735273a132)) = box27679_7_gram125_run32 := by decide +kernel

private def box27679_7_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram125_run32.bind (run row27679Orientation.signs 12 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3))).map Grid.toRows)
private def box27679_7_gram125_run64 : Option (Grid 12) := box27679_7_gram125_run64Rows.map Grid.ofRows
private theorem box27679_7_gram125_run64_eq : (box27679_7_gram125_run32.bind (run row27679Orientation.signs 12 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3)) = box27679_7_gram125_run64 := by decide +kernel

private theorem box27679_7_gram125_run : box27679_7_gram124_left.bind (run row27679Orientation.signs 76 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3a973a673a173a0737532957185715471a371b49085a7a3875296a175a365b08475a3a673527375329571a821b490a3875296a365a165b08475a3a6735273a1329571b4909270a897a3976197b08475a382732173756376329871847182719741b4903270a397a387a087b1938193b08380739843914390438043734170414031) = box27679_7_gram125_run64 :=
  run_from_eq row27679Orientation.signs 32 44 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3a973a673a173a0737532957185715471a371b49085a7a3875296a175a365b08475a3a673527375329571a821b490a3875296a365a165b08475a3a6735273a1329571b4909270a897a3976197b08475a382732173756376329871847182719741b4903270a397a387a087b1938193b08380739843914390438043734170414031 box27679_7_gram125_run0_eq (run_from_eq row27679Orientation.signs 32 12 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3a973a673a173a0737532957185715471a371b49085a7a3875296a175a365b08475a3a673527375329571a821b490a3875296a365a165b08475a3a6735273a132 box27679_7_gram125_run32_eq (box27679_7_gram125_run64_eq))

def box27679_7_gram125 : Tree 12 := .close 76 0xa9b1a9b0a190a970a910a0b9b1a5a175a965b584b08475a3a973a673a173a0737532957185715471a371b49085a7a3875296a175a365b08475a3a673527375329571a821b490a3875296a365a165b08475a3a6735273a1329571b4909270a897a3976197b08475a382732173756376329871847182719741b4903270a397a387a087b1938193b08380739843914390438043734170414031
private theorem box27679_7_gram125_checked : box27679_7_gram125.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram124_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram125_run (by decide +kernel)

private def box27679_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram124_right.bind (run row27679Orientation.signs 32 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584b084a854a6738571a4715471a371a0515041b49085a7a387a1877596a165b08475a3a673a17395715471a821b490a387a365a165b08475a3a973a673a821a321b49075baa387a165b084a673a132b790b490a897a3976197b0848273217376328471827197413270a387b19381939843b5439143904380437341704154314031))).map Grid.toRows)
private def box27679_7_gram126_run0 : Option (Grid 12) := box27679_7_gram126_run0Rows.map Grid.ofRows
private theorem box27679_7_gram126_run0_eq : (box27679_7_gram124_right.bind (run row27679Orientation.signs 32 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584b084a854a6738571a4715471a371a0515041b49085a7a387a1877596a165b08475a3a673a17395715471a821b490a387a365a165b08475a3a973a673a821a321b49075baa387a165b084a673a132b790b490a897a3976197b0848273217376328471827197413270a387b19381939843b5439143904380437341704154314031)) = box27679_7_gram126_run0 := by decide +kernel

private def box27679_7_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram126_run0.bind (run row27679Orientation.signs 32 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584b084a854a6738571a4715471a371a0515041b49085a7a387a1877596a165b08475a3a673a17395715471a821b490a387a365a165b08475a3a973a673a821a321))).map Grid.toRows)
private def box27679_7_gram126_run32 : Option (Grid 12) := box27679_7_gram126_run32Rows.map Grid.ofRows
private theorem box27679_7_gram126_run32_eq : (box27679_7_gram126_run0.bind (run row27679Orientation.signs 32 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584b084a854a6738571a4715471a371a0515041b49085a7a387a1877596a165b08475a3a673a17395715471a821b490a387a365a165b08475a3a973a673a821a321)) = box27679_7_gram126_run32 := by decide +kernel

private def box27679_7_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram126_run32.bind (run row27679Orientation.signs 16 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584))).map Grid.toRows)
private def box27679_7_gram126_run64 : Option (Grid 12) := box27679_7_gram126_run64Rows.map Grid.ofRows
private theorem box27679_7_gram126_run64_eq : (box27679_7_gram126_run32.bind (run row27679Orientation.signs 16 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584)) = box27679_7_gram126_run64 := by decide +kernel

private theorem box27679_7_gram126_run : box27679_7_gram124_right.bind (run row27679Orientation.signs 80 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584b084a854a6738571a4715471a371a0515041b49085a7a387a1877596a165b08475a3a673a17395715471a821b490a387a365a165b08475a3a973a673a821a321b49075baa387a165b084a673a132b790b490a897a3976197b0848273217376328471827197413270a387b19381939843b5439143904380437341704154314031) = box27679_7_gram126_run64 :=
  run_from_eq row27679Orientation.signs 32 48 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584b084a854a6738571a4715471a371a0515041b49085a7a387a1877596a165b08475a3a673a17395715471a821b490a387a365a165b08475a3a973a673a821a321b49075baa387a165b084a673a132b790b490a897a3976197b0848273217376328471827197413270a387b19381939843b5439143904380437341704154314031 box27679_7_gram126_run0_eq (run_from_eq row27679Orientation.signs 32 16 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584b084a854a6738571a4715471a371a0515041b49085a7a387a1877596a165b08475a3a673a17395715471a821b490a387a365a165b08475a3a973a673a821a321 box27679_7_gram126_run32_eq (box27679_7_gram126_run64_eq))

def box27679_7_gram126 : Tree 12 := .close 80 0xa0b4b0a4b084b091a091a4718471a9b0a4b0b49081a7a187a087b1a5a165b584b084a854a6738571a4715471a371a0515041b49085a7a387a1877596a165b08475a3a673a17395715471a821b490a387a365a165b08475a3a973a673a821a321b49075baa387a165b084a673a132b790b490a897a3976197b0848273217376328471827197413270a387b19381939843b5439143904380437341704154314031
private theorem box27679_7_gram126_checked : box27679_7_gram126.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram124_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram126_run (by decide +kernel)

def box27679_7_gram124 : Tree 12 := .split 5 0x9740a897547197417041 3 4 (161538471108850) box27679_7_gram125 box27679_7_gram126
private theorem box27679_7_gram124_checked : box27679_7_gram124.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram123_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram124_run box27679_7_gram124_left_eq box27679_7_gram124_right_eq box27679_7_gram125_checked box27679_7_gram126_checked

private def box27679_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram123_right.bind (run row27679Orientation.signs 2 0xa8979741))).map Grid.toRows)
private def box27679_7_gram127_run0 : Option (Grid 12) := box27679_7_gram127_run0Rows.map Grid.ofRows
private theorem box27679_7_gram127_run0_eq : (box27679_7_gram123_right.bind (run row27679Orientation.signs 2 0xa8979741)) = box27679_7_gram127_run0 := by decide +kernel

private theorem box27679_7_gram127_run : box27679_7_gram123_right.bind (run row27679Orientation.signs 2 0xa8979741) = box27679_7_gram127_run0 :=
  box27679_7_gram127_run0_eq

private def box27679_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram127_run0 0 0 3 4 (161538471108850) false).map Grid.toRows)
private def box27679_7_gram127_left : Option (Grid 12) := box27679_7_gram127_leftRows.map Grid.ofRows
private theorem box27679_7_gram127_left_eq : splitChild? row27679Orientation.signs box27679_7_gram127_run0 0 0 3 4 (161538471108850) false = box27679_7_gram127_left := by decide +kernel

private def box27679_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram127_run0 0 0 3 4 (161538471108850) true).map Grid.toRows)
private def box27679_7_gram127_right : Option (Grid 12) := box27679_7_gram127_rightRows.map Grid.ofRows
private theorem box27679_7_gram127_right_eq : splitChild? row27679Orientation.signs box27679_7_gram127_run0 0 0 3 4 (161538471108850) true = box27679_7_gram127_right := by decide +kernel

private def box27679_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram127_left.bind (run row27679Orientation.signs 32 0x97617621219661a521a5926552a3a673a273a1739571a371a38775965296a895a365a16575a3a673a13295718571927085a7a8976197a36575a3a973a673217375637632987197413270a397a38791439043734170414031))).map Grid.toRows)
private def box27679_7_gram128_run0 : Option (Grid 12) := box27679_7_gram128_run0Rows.map Grid.ofRows
private theorem box27679_7_gram128_run0_eq : (box27679_7_gram127_left.bind (run row27679Orientation.signs 32 0x97617621219661a521a5926552a3a673a273a1739571a371a38775965296a895a365a16575a3a673a13295718571927085a7a8976197a36575a3a973a673217375637632987197413270a397a38791439043734170414031)) = box27679_7_gram128_run0 := by decide +kernel

private def box27679_7_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram128_run0.bind (run row27679Orientation.signs 12 0x97617621219661a521a5926552a3a673a273a1739571a371))).map Grid.toRows)
private def box27679_7_gram128_run32 : Option (Grid 12) := box27679_7_gram128_run32Rows.map Grid.ofRows
private theorem box27679_7_gram128_run32_eq : (box27679_7_gram128_run0.bind (run row27679Orientation.signs 12 0x97617621219661a521a5926552a3a673a273a1739571a371)) = box27679_7_gram128_run32 := by decide +kernel

private theorem box27679_7_gram128_run : box27679_7_gram127_left.bind (run row27679Orientation.signs 44 0x97617621219661a521a5926552a3a673a273a1739571a371a38775965296a895a365a16575a3a673a13295718571927085a7a8976197a36575a3a973a673217375637632987197413270a397a38791439043734170414031) = box27679_7_gram128_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x97617621219661a521a5926552a3a673a273a1739571a371a38775965296a895a365a16575a3a673a13295718571927085a7a8976197a36575a3a973a673217375637632987197413270a397a38791439043734170414031 box27679_7_gram128_run0_eq (box27679_7_gram128_run32_eq)

def box27679_7_gram128 : Tree 12 := .close 44 0x97617621219661a521a5926552a3a673a273a1739571a371a38775965296a895a365a16575a3a673a13295718571927085a7a8976197a36575a3a973a673217375637632987197413270a397a38791439043734170414031
private theorem box27679_7_gram128_checked : box27679_7_gram128.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram127_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram128_run (by decide +kernel)

private def box27679_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram127_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471a165a673a173a371a821b490a387a365a165b084a673a132b490a897a3976197b0848273217376328471974198313270a38781939843914390438043734170414031))).map Grid.toRows)
private def box27679_7_gram129_run0 : Option (Grid 12) := box27679_7_gram129_run0Rows.map Grid.ofRows
private theorem box27679_7_gram129_run0_eq : (box27679_7_gram127_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471a165a673a173a371a821b490a387a365a165b084a673a132b490a897a3976197b0848273217376328471974198313270a38781939843914390438043734170414031)) = box27679_7_gram129_run0 := by decide +kernel

private def box27679_7_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram129_run0.bind (run row27679Orientation.signs 4 0xa8b4a871a471a165))).map Grid.toRows)
private def box27679_7_gram129_run32 : Option (Grid 12) := box27679_7_gram129_run32Rows.map Grid.ofRows
private theorem box27679_7_gram129_run32_eq : (box27679_7_gram129_run0.bind (run row27679Orientation.signs 4 0xa8b4a871a471a165)) = box27679_7_gram129_run32 := by decide +kernel

private theorem box27679_7_gram129_run : box27679_7_gram127_right.bind (run row27679Orientation.signs 36 0xa8b4a871a471a165a673a173a371a821b490a387a365a165b084a673a132b490a897a3976197b0848273217376328471974198313270a38781939843914390438043734170414031) = box27679_7_gram129_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0xa8b4a871a471a165a673a173a371a821b490a387a365a165b084a673a132b490a897a3976197b0848273217376328471974198313270a38781939843914390438043734170414031 box27679_7_gram129_run0_eq (box27679_7_gram129_run32_eq)

def box27679_7_gram129 : Tree 12 := .close 36 0xa8b4a871a471a165a673a173a371a821b490a387a365a165b084a673a132b490a897a3976197b0848273217376328471974198313270a38781939843914390438043734170414031
private theorem box27679_7_gram129_checked : box27679_7_gram129.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram127_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram129_run (by decide +kernel)

def box27679_7_gram127 : Tree 12 := .split 2 0xa8979741 3 4 (161538471108850) box27679_7_gram128 box27679_7_gram129
private theorem box27679_7_gram127_checked : box27679_7_gram127.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram123_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram127_run box27679_7_gram127_left_eq box27679_7_gram127_right_eq box27679_7_gram128_checked box27679_7_gram129_checked

def box27679_7_gram123 : Tree 12 := .split 8 0x98319140b38481939843914390434031 1 7 (-90101998085155) box27679_7_gram124 box27679_7_gram127
private theorem box27679_7_gram123_checked : box27679_7_gram123.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram123_run box27679_7_gram123_left_eq box27679_7_gram123_right_eq box27679_7_gram124_checked box27679_7_gram127_checked

def box27679_7_gram115 : Tree 12 := .split 2 0x70317341 3 4 (156515704521614) box27679_7_gram116 box27679_7_gram123
theorem box27679_7_gram115_checked : box27679_7_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram114_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram115_run box27679_7_gram115_left_eq box27679_7_gram115_right_eq box27679_7_gram116_checked box27679_7_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
