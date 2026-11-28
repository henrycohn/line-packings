module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box25292_7_start : Option (Grid 12) := box25292_7_startRows.map Grid.ofRows
private theorem box25292_7_start_eq : (some (angleStart row25292Pattern row25292Cuts (206373934487043, 206743370393976))) = box25292_7_start := by decide +kernel

private def box25292_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_start.bind (run row25292Orientation.signs 12 0x327142802180b67474838073985390539043827187612160))).map Grid.toRows)
private def box25292_7_gram0_run0 : Option (Grid 12) := box25292_7_gram0_run0Rows.map Grid.ofRows
private theorem box25292_7_gram0_run0_eq : (box25292_7_start.bind (run row25292Orientation.signs 12 0x327142802180b67474838073985390539043827187612160)) = box25292_7_gram0_run0 := by decide +kernel

private theorem box25292_7_gram0_run : box25292_7_start.bind (run row25292Orientation.signs 12 0x327142802180b67474838073985390539043827187612160) = box25292_7_gram0_run0 :=
  box25292_7_gram0_run0_eq

private def box25292_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram0_run0 0 0 0 9 (-56072601478942) false).map Grid.toRows)
private def box25292_7_gram0_left : Option (Grid 12) := box25292_7_gram0_leftRows.map Grid.ofRows
private theorem box25292_7_gram0_left_eq : splitChild? row25292Orientation.signs box25292_7_gram0_run0 0 0 0 9 (-56072601478942) false = box25292_7_gram0_left := by decide +kernel

private def box25292_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram0_run0 0 0 0 9 (-56072601478942) true).map Grid.toRows)
private def box25292_7_gram0_right : Option (Grid 12) := box25292_7_gram0_rightRows.map Grid.ofRows
private theorem box25292_7_gram0_right_eq : splitChild? row25292Orientation.signs box25292_7_gram0_run0 0 0 0 9 (-56072601478942) true = box25292_7_gram0_right := by decide +kernel

private def box25292_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram0_left.bind (run row25292Orientation.signs 21 0x607498646082826176212130321032719640213032103271213032103271213032103271924021303210))).map Grid.toRows)
private def box25292_7_gram1_run0 : Option (Grid 12) := box25292_7_gram1_run0Rows.map Grid.ofRows
private theorem box25292_7_gram1_run0_eq : (box25292_7_gram0_left.bind (run row25292Orientation.signs 21 0x607498646082826176212130321032719640213032103271213032103271213032103271924021303210)) = box25292_7_gram1_run0 := by decide +kernel

private theorem box25292_7_gram1_run : box25292_7_gram0_left.bind (run row25292Orientation.signs 21 0x607498646082826176212130321032719640213032103271213032103271213032103271924021303210) = box25292_7_gram1_run0 :=
  box25292_7_gram1_run0_eq

private def box25292_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram1_run0 0 0 0 9 (-98764792172721) false).map Grid.toRows)
private def box25292_7_gram1_left : Option (Grid 12) := box25292_7_gram1_leftRows.map Grid.ofRows
private theorem box25292_7_gram1_left_eq : splitChild? row25292Orientation.signs box25292_7_gram1_run0 0 0 0 9 (-98764792172721) false = box25292_7_gram1_left := by decide +kernel

private def box25292_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram1_run0 0 0 0 9 (-98764792172721) true).map Grid.toRows)
private def box25292_7_gram1_right : Option (Grid 12) := box25292_7_gram1_rightRows.map Grid.ofRows
private theorem box25292_7_gram1_right_eq : splitChild? row25292Orientation.signs box25292_7_gram1_run0 0 0 0 9 (-98764792172721) true = box25292_7_gram1_right := by decide +kernel

private def box25292_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram1_left.bind (run row25292Orientation.signs 6 0x906292819861964091409830))).map Grid.toRows)
private def box25292_7_gram2_run0 : Option (Grid 12) := box25292_7_gram2_run0Rows.map Grid.ofRows
private theorem box25292_7_gram2_run0_eq : (box25292_7_gram1_left.bind (run row25292Orientation.signs 6 0x906292819861964091409830)) = box25292_7_gram2_run0 := by decide +kernel

private theorem box25292_7_gram2_run : box25292_7_gram1_left.bind (run row25292Orientation.signs 6 0x906292819861964091409830) = box25292_7_gram2_run0 :=
  box25292_7_gram2_run0_eq

def box25292_7_gram2 : Tree 12 := .close 6 0x906292819861964091409830
private theorem box25292_7_gram2_checked : box25292_7_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box25292_7_gram2_run (by decide +kernel)

private def box25292_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram1_right.bind (run row25292Orientation.signs 1 0x4280))).map Grid.toRows)
private def box25292_7_gram3_run0 : Option (Grid 12) := box25292_7_gram3_run0Rows.map Grid.ofRows
private theorem box25292_7_gram3_run0_eq : (box25292_7_gram1_right.bind (run row25292Orientation.signs 1 0x4280)) = box25292_7_gram3_run0 := by decide +kernel

private theorem box25292_7_gram3_run : box25292_7_gram1_right.bind (run row25292Orientation.signs 1 0x4280) = box25292_7_gram3_run0 :=
  box25292_7_gram3_run0_eq

private def box25292_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram3_run0 0 0 2 4 (-92203319173619) false).map Grid.toRows)
private def box25292_7_gram3_left : Option (Grid 12) := box25292_7_gram3_leftRows.map Grid.ofRows
private theorem box25292_7_gram3_left_eq : splitChild? row25292Orientation.signs box25292_7_gram3_run0 0 0 2 4 (-92203319173619) false = box25292_7_gram3_left := by decide +kernel

private def box25292_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram3_run0 0 0 2 4 (-92203319173619) true).map Grid.toRows)
private def box25292_7_gram3_right : Option (Grid 12) := box25292_7_gram3_rightRows.map Grid.ofRows
private theorem box25292_7_gram3_right_eq : splitChild? row25292Orientation.signs box25292_7_gram3_run0 0 0 2 4 (-92203319173619) true = box25292_7_gram3_right := by decide +kernel

private theorem box25292_7_gram4_run : box25292_7_gram3_left.bind (run row25292Orientation.signs 0 0x0) = box25292_7_gram3_left :=
  run_from_zero row25292Orientation.signs 0 box25292_7_gram3_left

private def box25292_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram3_left 0 0 0 9 (-77418696825832) false).map Grid.toRows)
private def box25292_7_gram4_left : Option (Grid 12) := box25292_7_gram4_leftRows.map Grid.ofRows
private theorem box25292_7_gram4_left_eq : splitChild? row25292Orientation.signs box25292_7_gram3_left 0 0 0 9 (-77418696825832) false = box25292_7_gram4_left := by decide +kernel

private def box25292_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram3_left 0 0 0 9 (-77418696825832) true).map Grid.toRows)
private def box25292_7_gram4_right : Option (Grid 12) := box25292_7_gram4_rightRows.map Grid.ofRows
private theorem box25292_7_gram4_right_eq : splitChild? row25292Orientation.signs box25292_7_gram3_left 0 0 0 9 (-77418696825832) true = box25292_7_gram4_right := by decide +kernel

private def box25292_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram4_left.bind (run row25292Orientation.signs 7 0x9320923132909280984093409140))).map Grid.toRows)
private def box25292_7_gram5_run0 : Option (Grid 12) := box25292_7_gram5_run0Rows.map Grid.ofRows
private theorem box25292_7_gram5_run0_eq : (box25292_7_gram4_left.bind (run row25292Orientation.signs 7 0x9320923132909280984093409140)) = box25292_7_gram5_run0 := by decide +kernel

private theorem box25292_7_gram5_run : box25292_7_gram4_left.bind (run row25292Orientation.signs 7 0x9320923132909280984093409140) = box25292_7_gram5_run0 :=
  box25292_7_gram5_run0_eq

def box25292_7_gram5 : Tree 12 := .close 7 0x9320923132909280984093409140
private theorem box25292_7_gram5_checked : box25292_7_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_7_gram5_run (by decide +kernel)

private def box25292_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720703232909280984097409340))).map Grid.toRows)
private def box25292_7_gram6_run0 : Option (Grid 12) := box25292_7_gram6_run0Rows.map Grid.ofRows
private theorem box25292_7_gram6_run0_eq : (box25292_7_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720703232909280984097409340)) = box25292_7_gram6_run0 := by decide +kernel

private theorem box25292_7_gram6_run : box25292_7_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720703232909280984097409340) = box25292_7_gram6_run0 :=
  box25292_7_gram6_run0_eq

def box25292_7_gram6 : Tree 12 := .close 8 0x74b99720703232909280984097409340
private theorem box25292_7_gram6_checked : box25292_7_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_7_gram6_run (by decide +kernel)

def box25292_7_gram4 : Tree 12 := .split 0 0x0 0 9 (-77418696825832) box25292_7_gram5 box25292_7_gram6
private theorem box25292_7_gram4_checked : box25292_7_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box25292_7_gram4_run box25292_7_gram4_left_eq box25292_7_gram4_right_eq box25292_7_gram5_checked box25292_7_gram6_checked

private def box25292_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram3_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_7_gram7_run0 : Option (Grid 12) := box25292_7_gram7_run0Rows.map Grid.ofRows
private theorem box25292_7_gram7_run0_eq : (box25292_7_gram3_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_7_gram7_run0 := by decide +kernel

private theorem box25292_7_gram7_run : box25292_7_gram3_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_7_gram7_run0 :=
  box25292_7_gram7_run0_eq

def box25292_7_gram7 : Tree 12 := .close 2 0x82408420
private theorem box25292_7_gram7_checked : box25292_7_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_7_gram7_run (by decide +kernel)

def box25292_7_gram3 : Tree 12 := .split 1 0x4280 2 4 (-92203319173619) box25292_7_gram4 box25292_7_gram7
private theorem box25292_7_gram3_checked : box25292_7_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box25292_7_gram3_run box25292_7_gram3_left_eq box25292_7_gram3_right_eq box25292_7_gram4_checked box25292_7_gram7_checked

def box25292_7_gram1 : Tree 12 := .split 21 0x607498646082826176212130321032719640213032103271213032103271213032103271924021303210 0 9 (-98764792172721) box25292_7_gram2 box25292_7_gram3
private theorem box25292_7_gram1_checked : box25292_7_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_7_gram1_run box25292_7_gram1_left_eq box25292_7_gram1_right_eq box25292_7_gram2_checked box25292_7_gram3_checked

private def box25292_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram0_right.bind (run row25292Orientation.signs 12 0xb072b2749280428092818261904191809840924021303210))).map Grid.toRows)
private def box25292_7_gram8_run0 : Option (Grid 12) := box25292_7_gram8_run0Rows.map Grid.ofRows
private theorem box25292_7_gram8_run0_eq : (box25292_7_gram0_right.bind (run row25292Orientation.signs 12 0xb072b2749280428092818261904191809840924021303210)) = box25292_7_gram8_run0 := by decide +kernel

private theorem box25292_7_gram8_run : box25292_7_gram0_right.bind (run row25292Orientation.signs 12 0xb072b2749280428092818261904191809840924021303210) = box25292_7_gram8_run0 :=
  box25292_7_gram8_run0_eq

private def box25292_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram8_run0 0 0 0 9 (-13794452854738) false).map Grid.toRows)
private def box25292_7_gram8_left : Option (Grid 12) := box25292_7_gram8_leftRows.map Grid.ofRows
private theorem box25292_7_gram8_left_eq : splitChild? row25292Orientation.signs box25292_7_gram8_run0 0 0 0 9 (-13794452854738) false = box25292_7_gram8_left := by decide +kernel

private def box25292_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram8_run0 0 0 0 9 (-13794452854738) true).map Grid.toRows)
private def box25292_7_gram8_right : Option (Grid 12) := box25292_7_gram8_rightRows.map Grid.ofRows
private theorem box25292_7_gram8_right_eq : splitChild? row25292Orientation.signs box25292_7_gram8_run0 0 0 0 9 (-13794452854738) true = box25292_7_gram8_right := by decide +kernel

private def box25292_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram8_left.bind (run row25292Orientation.signs 1 0x9140))).map Grid.toRows)
private def box25292_7_gram9_run0 : Option (Grid 12) := box25292_7_gram9_run0Rows.map Grid.ofRows
private theorem box25292_7_gram9_run0_eq : (box25292_7_gram8_left.bind (run row25292Orientation.signs 1 0x9140)) = box25292_7_gram9_run0 := by decide +kernel

private theorem box25292_7_gram9_run : box25292_7_gram8_left.bind (run row25292Orientation.signs 1 0x9140) = box25292_7_gram9_run0 :=
  box25292_7_gram9_run0_eq

private def box25292_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram9_run0 0 0 2 4 (-91503036848043) false).map Grid.toRows)
private def box25292_7_gram9_left : Option (Grid 12) := box25292_7_gram9_leftRows.map Grid.ofRows
private theorem box25292_7_gram9_left_eq : splitChild? row25292Orientation.signs box25292_7_gram9_run0 0 0 2 4 (-91503036848043) false = box25292_7_gram9_left := by decide +kernel

private def box25292_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram9_run0 0 0 2 4 (-91503036848043) true).map Grid.toRows)
private def box25292_7_gram9_right : Option (Grid 12) := box25292_7_gram9_rightRows.map Grid.ofRows
private theorem box25292_7_gram9_right_eq : splitChild? row25292Orientation.signs box25292_7_gram9_run0 0 0 2 4 (-91503036848043) true = box25292_7_gram9_right := by decide +kernel

private def box25292_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram9_left.bind (run row25292Orientation.signs 32 0x74838761619496406074748370436082876176216194964021306074748370433271876182617621213061943271964060747621b1902130b07232712130b2743240))).map Grid.toRows)
private def box25292_7_gram10_run0 : Option (Grid 12) := box25292_7_gram10_run0Rows.map Grid.ofRows
private theorem box25292_7_gram10_run0_eq : (box25292_7_gram9_left.bind (run row25292Orientation.signs 32 0x74838761619496406074748370436082876176216194964021306074748370433271876182617621213061943271964060747621b1902130b07232712130b2743240)) = box25292_7_gram10_run0 := by decide +kernel

private def box25292_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram10_run0.bind (run row25292Orientation.signs 1 0x7483))).map Grid.toRows)
private def box25292_7_gram10_run32 : Option (Grid 12) := box25292_7_gram10_run32Rows.map Grid.ofRows
private theorem box25292_7_gram10_run32_eq : (box25292_7_gram10_run0.bind (run row25292Orientation.signs 1 0x7483)) = box25292_7_gram10_run32 := by decide +kernel

private theorem box25292_7_gram10_run : box25292_7_gram9_left.bind (run row25292Orientation.signs 33 0x74838761619496406074748370436082876176216194964021306074748370433271876182617621213061943271964060747621b1902130b07232712130b2743240) = box25292_7_gram10_run32 :=
  run_from_eq row25292Orientation.signs 32 1 0x74838761619496406074748370436082876176216194964021306074748370433271876182617621213061943271964060747621b1902130b07232712130b2743240 box25292_7_gram10_run0_eq (box25292_7_gram10_run32_eq)

private def box25292_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram10_run32 0 0 0 9 (-34933527166840) false).map Grid.toRows)
private def box25292_7_gram10_left : Option (Grid 12) := box25292_7_gram10_leftRows.map Grid.ofRows
private theorem box25292_7_gram10_left_eq : splitChild? row25292Orientation.signs box25292_7_gram10_run32 0 0 0 9 (-34933527166840) false = box25292_7_gram10_left := by decide +kernel

private def box25292_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram10_run32 0 0 0 9 (-34933527166840) true).map Grid.toRows)
private def box25292_7_gram10_right : Option (Grid 12) := box25292_7_gram10_rightRows.map Grid.ofRows
private theorem box25292_7_gram10_right_eq : splitChild? row25292Orientation.signs box25292_7_gram10_run32 0 0 0 9 (-34933527166840) true = box25292_7_gram10_right := by decide +kernel

private def box25292_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram10_left.bind (run row25292Orientation.signs 32 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b94276b1a5a185b6946194607454936082826197415341762185219640214074b9427661946074549352936082b1727032327182619741534176213290928021809840964074b96194607454937483807360827032327187618261974153417621329096409230213074b961946074b09370325491974132909640934091409230))).map Grid.toRows)
private def box25292_7_gram11_run0 : Option (Grid 12) := box25292_7_gram11_run0Rows.map Grid.ofRows
private theorem box25292_7_gram11_run0_eq : (box25292_7_gram10_left.bind (run row25292Orientation.signs 32 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b94276b1a5a185b6946194607454936082826197415341762185219640214074b9427661946074549352936082b1727032327182619741534176213290928021809840964074b96194607454937483807360827032327187618261974153417621329096409230213074b961946074b09370325491974132909640934091409230)) = box25292_7_gram11_run0 := by decide +kernel

private def box25292_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram11_run0.bind (run row25292Orientation.signs 32 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b94276b1a5a185b6946194607454936082826197415341762185219640214074b9427661946074549352936082b172703232718261974153417621329092802180))).map Grid.toRows)
private def box25292_7_gram11_run32 : Option (Grid 12) := box25292_7_gram11_run32Rows.map Grid.ofRows
private theorem box25292_7_gram11_run32_eq : (box25292_7_gram11_run0.bind (run row25292Orientation.signs 32 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b94276b1a5a185b6946194607454936082826197415341762185219640214074b9427661946074549352936082b172703232718261974153417621329092802180)) = box25292_7_gram11_run32 := by decide +kernel

private def box25292_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram11_run32.bind (run row25292Orientation.signs 17 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b9))).map Grid.toRows)
private def box25292_7_gram11_run64 : Option (Grid 12) := box25292_7_gram11_run64Rows.map Grid.ofRows
private theorem box25292_7_gram11_run64_eq : (box25292_7_gram11_run32.bind (run row25292Orientation.signs 17 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b9)) = box25292_7_gram11_run64 := by decide +kernel

private theorem box25292_7_gram11_run : box25292_7_gram10_left.bind (run row25292Orientation.signs 81 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b94276b1a5a185b6946194607454936082826197415341762185219640214074b9427661946074549352936082b1727032327182619741534176213290928021809840964074b96194607454937483807360827032327187618261974153417621329096409230213074b961946074b09370325491974132909640934091409230) = box25292_7_gram11_run64 :=
  run_from_eq row25292Orientation.signs 32 49 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b94276b1a5a185b6946194607454936082826197415341762185219640214074b9427661946074549352936082b1727032327182619741534176213290928021809840964074b96194607454937483807360827032327187618261974153417621329096409230213074b961946074b09370325491974132909640934091409230 box25292_7_gram11_run0_eq (run_from_eq row25292Orientation.signs 32 17 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b94276b1a5a185b6946194607454936082826197415341762185219640214074b9427661946074549352936082b172703232718261974153417621329092802180 box25292_7_gram11_run32_eq (box25292_7_gram11_run64_eq))

def box25292_7_gram11 : Tree 12 := .close 81 0xb195b541b490b540b497b17661949764b681974150417621b89096402140982074b94276b1a5a185b6946194607454936082826197415341762185219640214074b9427661946074549352936082b1727032327182619741534176213290928021809840964074b96194607454937483807360827032327187618261974153417621329096409230213074b961946074b09370325491974132909640934091409230
private theorem box25292_7_gram11_checked : box25292_7_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_7_gram11_run (by decide +kernel)

private def box25292_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram10_right.bind (run row25292Orientation.signs 16 0x8261504154904276a185619450938073854353415493b0935491934091409230))).map Grid.toRows)
private def box25292_7_gram12_run0 : Option (Grid 12) := box25292_7_gram12_run0Rows.map Grid.ofRows
private theorem box25292_7_gram12_run0_eq : (box25292_7_gram10_right.bind (run row25292Orientation.signs 16 0x8261504154904276a185619450938073854353415493b0935491934091409230)) = box25292_7_gram12_run0 := by decide +kernel

private theorem box25292_7_gram12_run : box25292_7_gram10_right.bind (run row25292Orientation.signs 16 0x8261504154904276a185619450938073854353415493b0935491934091409230) = box25292_7_gram12_run0 :=
  box25292_7_gram12_run0_eq

private def box25292_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram12_run0 0 0 2 4 (-110471612786152) false).map Grid.toRows)
private def box25292_7_gram12_left : Option (Grid 12) := box25292_7_gram12_leftRows.map Grid.ofRows
private theorem box25292_7_gram12_left_eq : splitChild? row25292Orientation.signs box25292_7_gram12_run0 0 0 2 4 (-110471612786152) false = box25292_7_gram12_left := by decide +kernel

private def box25292_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram12_run0 0 0 2 4 (-110471612786152) true).map Grid.toRows)
private def box25292_7_gram12_right : Option (Grid 12) := box25292_7_gram12_rightRows.map Grid.ofRows
private theorem box25292_7_gram12_right_eq : splitChild? row25292Orientation.signs box25292_7_gram12_run0 0 0 2 4 (-110471612786152) true = box25292_7_gram12_right := by decide +kernel

private def box25292_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram12_left.bind (run row25292Orientation.signs 32 0xa182a152a2b1b27152717541a280214075b974b9a2b7b2974276b176b195a18597b4b694b294b674617452938073b542a081a7618261872176218521b4909740964092402140923052302130a185b2746174607452937143b472b07274627032a681762132408510))).map Grid.toRows)
private def box25292_7_gram13_run0 : Option (Grid 12) := box25292_7_gram13_run0Rows.map Grid.ofRows
private theorem box25292_7_gram13_run0_eq : (box25292_7_gram12_left.bind (run row25292Orientation.signs 32 0xa182a152a2b1b27152717541a280214075b974b9a2b7b2974276b176b195a18597b4b694b294b674617452938073b542a081a7618261872176218521b4909740964092402140923052302130a185b2746174607452937143b472b07274627032a681762132408510)) = box25292_7_gram13_run0 := by decide +kernel

private def box25292_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram13_run0.bind (run row25292Orientation.signs 20 0xa182a152a2b1b27152717541a280214075b974b9a2b7b2974276b176b195a18597b4b694b294b674))).map Grid.toRows)
private def box25292_7_gram13_run32 : Option (Grid 12) := box25292_7_gram13_run32Rows.map Grid.ofRows
private theorem box25292_7_gram13_run32_eq : (box25292_7_gram13_run0.bind (run row25292Orientation.signs 20 0xa182a152a2b1b27152717541a280214075b974b9a2b7b2974276b176b195a18597b4b694b294b674)) = box25292_7_gram13_run32 := by decide +kernel

private theorem box25292_7_gram13_run : box25292_7_gram12_left.bind (run row25292Orientation.signs 52 0xa182a152a2b1b27152717541a280214075b974b9a2b7b2974276b176b195a18597b4b694b294b674617452938073b542a081a7618261872176218521b4909740964092402140923052302130a185b2746174607452937143b472b07274627032a681762132408510) = box25292_7_gram13_run32 :=
  run_from_eq row25292Orientation.signs 32 20 0xa182a152a2b1b27152717541a280214075b974b9a2b7b2974276b176b195a18597b4b694b294b674617452938073b542a081a7618261872176218521b4909740964092402140923052302130a185b2746174607452937143b472b07274627032a681762132408510 box25292_7_gram13_run0_eq (box25292_7_gram13_run32_eq)

def box25292_7_gram13 : Tree 12 := .close 52 0xa182a152a2b1b27152717541a280214075b974b9a2b7b2974276b176b195a18597b4b694b294b674617452938073b542a081a7618261872176218521b4909740964092402140923052302130a185b2746174607452937143b472b07274627032a681762132408510
private theorem box25292_7_gram13_checked : box25292_7_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box25292_7_gram13_run (by decide +kernel)

private def box25292_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram12_right.bind (run row25292Orientation.signs 32 0xb195b1727132b251b541b490b54021303210b497b176b1a5a185b694529397837483b692b07296429832853281327032872176215290984092408240324021408420))).map Grid.toRows)
private def box25292_7_gram14_run0 : Option (Grid 12) := box25292_7_gram14_run0Rows.map Grid.ofRows
private theorem box25292_7_gram14_run0_eq : (box25292_7_gram12_right.bind (run row25292Orientation.signs 32 0xb195b1727132b251b541b490b54021303210b497b176b1a5a185b694529397837483b692b07296429832853281327032872176215290984092408240324021408420)) = box25292_7_gram14_run0 := by decide +kernel

private def box25292_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram14_run0.bind (run row25292Orientation.signs 1 0xb195))).map Grid.toRows)
private def box25292_7_gram14_run32 : Option (Grid 12) := box25292_7_gram14_run32Rows.map Grid.ofRows
private theorem box25292_7_gram14_run32_eq : (box25292_7_gram14_run0.bind (run row25292Orientation.signs 1 0xb195)) = box25292_7_gram14_run32 := by decide +kernel

private theorem box25292_7_gram14_run : box25292_7_gram12_right.bind (run row25292Orientation.signs 33 0xb195b1727132b251b541b490b54021303210b497b176b1a5a185b694529397837483b692b07296429832853281327032872176215290984092408240324021408420) = box25292_7_gram14_run32 :=
  run_from_eq row25292Orientation.signs 32 1 0xb195b1727132b251b541b490b54021303210b497b176b1a5a185b694529397837483b692b07296429832853281327032872176215290984092408240324021408420 box25292_7_gram14_run0_eq (box25292_7_gram14_run32_eq)

def box25292_7_gram14 : Tree 12 := .close 33 0xb195b1727132b251b541b490b54021303210b497b176b1a5a185b694529397837483b692b07296429832853281327032872176215290984092408240324021408420
private theorem box25292_7_gram14_checked : box25292_7_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box25292_7_gram14_run (by decide +kernel)

def box25292_7_gram12 : Tree 12 := .split 16 0x8261504154904276a185619450938073854353415493b0935491934091409230 2 4 (-110471612786152) box25292_7_gram13 box25292_7_gram14
private theorem box25292_7_gram12_checked : box25292_7_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box25292_7_gram12_run box25292_7_gram12_left_eq box25292_7_gram12_right_eq box25292_7_gram13_checked box25292_7_gram14_checked

def box25292_7_gram10 : Tree 12 := .split 33 0x74838761619496406074748370436082876176216194964021306074748370433271876182617621213061943271964060747621b1902130b07232712130b2743240 0 9 (-34933527166840) box25292_7_gram11 box25292_7_gram12
private theorem box25292_7_gram10_checked : box25292_7_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_7_gram10_run box25292_7_gram10_left_eq box25292_7_gram10_right_eq box25292_7_gram11_checked box25292_7_gram12_checked

private def box25292_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram9_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_7_gram15_run0 : Option (Grid 12) := box25292_7_gram15_run0Rows.map Grid.ofRows
private theorem box25292_7_gram15_run0_eq : (box25292_7_gram9_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_7_gram15_run0 := by decide +kernel

private theorem box25292_7_gram15_run : box25292_7_gram9_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_7_gram15_run0 :=
  box25292_7_gram15_run0_eq

def box25292_7_gram15 : Tree 12 := .close 2 0x82408420
private theorem box25292_7_gram15_checked : box25292_7_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box25292_7_gram15_run (by decide +kernel)

def box25292_7_gram9 : Tree 12 := .split 1 0x9140 2 4 (-91503036848043) box25292_7_gram10 box25292_7_gram15
private theorem box25292_7_gram9_checked : box25292_7_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_7_gram9_run box25292_7_gram9_left_eq box25292_7_gram9_right_eq box25292_7_gram10_checked box25292_7_gram15_checked

private def box25292_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram8_right.bind (run row25292Orientation.signs 7 0x5041549350935491b19093409140))).map Grid.toRows)
private def box25292_7_gram16_run0 : Option (Grid 12) := box25292_7_gram16_run0Rows.map Grid.ofRows
private theorem box25292_7_gram16_run0_eq : (box25292_7_gram8_right.bind (run row25292Orientation.signs 7 0x5041549350935491b19093409140)) = box25292_7_gram16_run0 := by decide +kernel

private theorem box25292_7_gram16_run : box25292_7_gram8_right.bind (run row25292Orientation.signs 7 0x5041549350935491b19093409140) = box25292_7_gram16_run0 :=
  box25292_7_gram16_run0_eq

private def box25292_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram16_run0 0 0 2 4 (-91275425504330) false).map Grid.toRows)
private def box25292_7_gram16_left : Option (Grid 12) := box25292_7_gram16_leftRows.map Grid.ofRows
private theorem box25292_7_gram16_left_eq : splitChild? row25292Orientation.signs box25292_7_gram16_run0 0 0 2 4 (-91275425504330) false = box25292_7_gram16_left := by decide +kernel

private def box25292_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram16_run0 0 0 2 4 (-91275425504330) true).map Grid.toRows)
private def box25292_7_gram16_right : Option (Grid 12) := box25292_7_gram16_rightRows.map Grid.ofRows
private theorem box25292_7_gram16_right_eq : splitChild? row25292Orientation.signs box25292_7_gram16_run0 0 0 2 4 (-91275425504330) true = box25292_7_gram16_right := by decide +kernel

private def box25292_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram16_left.bind (run row25292Orientation.signs 11 0x76212130b172327182612130b07232712130b2743240))).map Grid.toRows)
private def box25292_7_gram17_run0 : Option (Grid 12) := box25292_7_gram17_run0Rows.map Grid.ofRows
private theorem box25292_7_gram17_run0_eq : (box25292_7_gram16_left.bind (run row25292Orientation.signs 11 0x76212130b172327182612130b07232712130b2743240)) = box25292_7_gram17_run0 := by decide +kernel

private theorem box25292_7_gram17_run : box25292_7_gram16_left.bind (run row25292Orientation.signs 11 0x76212130b172327182612130b07232712130b2743240) = box25292_7_gram17_run0 :=
  box25292_7_gram17_run0_eq

private def box25292_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram17_run0 0 0 0 9 (7344621457364) false).map Grid.toRows)
private def box25292_7_gram17_left : Option (Grid 12) := box25292_7_gram17_leftRows.map Grid.ofRows
private theorem box25292_7_gram17_left_eq : splitChild? row25292Orientation.signs box25292_7_gram17_run0 0 0 0 9 (7344621457364) false = box25292_7_gram17_left := by decide +kernel

private def box25292_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_7_gram17_run0 0 0 0 9 (7344621457364) true).map Grid.toRows)
private def box25292_7_gram17_right : Option (Grid 12) := box25292_7_gram17_rightRows.map Grid.ofRows
private theorem box25292_7_gram17_right_eq : splitChild? row25292Orientation.signs box25292_7_gram17_run0 0 0 0 9 (7344621457364) true = box25292_7_gram17_right := by decide +kernel

private def box25292_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram17_left.bind (run row25292Orientation.signs 32 0xb681b871b671b890b1a8b0a8a195b6a1a681a081a951a980b1a8a195a081a051a980a185a0818510a1855093854353415041b8905490851050935491534150415490984093409140))).map Grid.toRows)
private def box25292_7_gram18_run0 : Option (Grid 12) := box25292_7_gram18_run0Rows.map Grid.ofRows
private theorem box25292_7_gram18_run0_eq : (box25292_7_gram17_left.bind (run row25292Orientation.signs 32 0xb681b871b671b890b1a8b0a8a195b6a1a681a081a951a980b1a8a195a081a051a980a185a0818510a1855093854353415041b8905490851050935491534150415490984093409140)) = box25292_7_gram18_run0 := by decide +kernel

private def box25292_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram18_run0.bind (run row25292Orientation.signs 4 0xb681b871b671b890))).map Grid.toRows)
private def box25292_7_gram18_run32 : Option (Grid 12) := box25292_7_gram18_run32Rows.map Grid.ofRows
private theorem box25292_7_gram18_run32_eq : (box25292_7_gram18_run0.bind (run row25292Orientation.signs 4 0xb681b871b671b890)) = box25292_7_gram18_run32 := by decide +kernel

private theorem box25292_7_gram18_run : box25292_7_gram17_left.bind (run row25292Orientation.signs 36 0xb681b871b671b890b1a8b0a8a195b6a1a681a081a951a980b1a8a195a081a051a980a185a0818510a1855093854353415041b8905490851050935491534150415490984093409140) = box25292_7_gram18_run32 :=
  run_from_eq row25292Orientation.signs 32 4 0xb681b871b671b890b1a8b0a8a195b6a1a681a081a951a980b1a8a195a081a051a980a185a0818510a1855093854353415041b8905490851050935491534150415490984093409140 box25292_7_gram18_run0_eq (box25292_7_gram18_run32_eq)

def box25292_7_gram18 : Tree 12 := .close 36 0xb681b871b671b890b1a8b0a8a195b6a1a681a081a951a980b1a8a195a081a051a980a185a0818510a1855093854353415041b8905490851050935491534150415490984093409140
private theorem box25292_7_gram18_checked : box25292_7_gram18.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box25292_7_gram18_run (by decide +kernel)

private def box25292_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram17_right.bind (run row25292Orientation.signs 32 0xa1b7a195b172a7b1b2a1a781a281a761a951a980a280b1a8a195a681a081a951a980a1858543a081a051b8908510a1855493b0935093854354915391984093409140))).map Grid.toRows)
private def box25292_7_gram19_run0 : Option (Grid 12) := box25292_7_gram19_run0Rows.map Grid.ofRows
private theorem box25292_7_gram19_run0_eq : (box25292_7_gram17_right.bind (run row25292Orientation.signs 32 0xa1b7a195b172a7b1b2a1a781a281a761a951a980a280b1a8a195a681a081a951a980a1858543a081a051b8908510a1855493b0935093854354915391984093409140)) = box25292_7_gram19_run0 := by decide +kernel

private def box25292_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram19_run0.bind (run row25292Orientation.signs 1 0xa1b7))).map Grid.toRows)
private def box25292_7_gram19_run32 : Option (Grid 12) := box25292_7_gram19_run32Rows.map Grid.ofRows
private theorem box25292_7_gram19_run32_eq : (box25292_7_gram19_run0.bind (run row25292Orientation.signs 1 0xa1b7)) = box25292_7_gram19_run32 := by decide +kernel

private theorem box25292_7_gram19_run : box25292_7_gram17_right.bind (run row25292Orientation.signs 33 0xa1b7a195b172a7b1b2a1a781a281a761a951a980a280b1a8a195a681a081a951a980a1858543a081a051b8908510a1855493b0935093854354915391984093409140) = box25292_7_gram19_run32 :=
  run_from_eq row25292Orientation.signs 32 1 0xa1b7a195b172a7b1b2a1a781a281a761a951a980a280b1a8a195a681a081a951a980a1858543a081a051b8908510a1855493b0935093854354915391984093409140 box25292_7_gram19_run0_eq (box25292_7_gram19_run32_eq)

def box25292_7_gram19 : Tree 12 := .close 33 0xa1b7a195b172a7b1b2a1a781a281a761a951a980a280b1a8a195a681a081a951a980a1858543a081a051b8908510a1855493b0935093854354915391984093409140
private theorem box25292_7_gram19_checked : box25292_7_gram19.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box25292_7_gram19_run (by decide +kernel)

def box25292_7_gram17 : Tree 12 := .split 11 0x76212130b172327182612130b07232712130b2743240 0 9 (7344621457364) box25292_7_gram18 box25292_7_gram19
private theorem box25292_7_gram17_checked : box25292_7_gram17.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box25292_7_gram17_run box25292_7_gram17_left_eq box25292_7_gram17_right_eq box25292_7_gram18_checked box25292_7_gram19_checked

private def box25292_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_7_gram16_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_7_gram20_run0 : Option (Grid 12) := box25292_7_gram20_run0Rows.map Grid.ofRows
private theorem box25292_7_gram20_run0_eq : (box25292_7_gram16_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_7_gram20_run0 := by decide +kernel

private theorem box25292_7_gram20_run : box25292_7_gram16_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_7_gram20_run0 :=
  box25292_7_gram20_run0_eq

def box25292_7_gram20 : Tree 12 := .close 2 0x82408420
private theorem box25292_7_gram20_checked : box25292_7_gram20.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box25292_7_gram20_run (by decide +kernel)

def box25292_7_gram16 : Tree 12 := .split 7 0x5041549350935491b19093409140 2 4 (-91275425504330) box25292_7_gram17 box25292_7_gram20
private theorem box25292_7_gram16_checked : box25292_7_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box25292_7_gram16_run box25292_7_gram16_left_eq box25292_7_gram16_right_eq box25292_7_gram17_checked box25292_7_gram20_checked

def box25292_7_gram8 : Tree 12 := .split 12 0xb072b2749280428092818261904191809840924021303210 0 9 (-13794452854738) box25292_7_gram9 box25292_7_gram16
private theorem box25292_7_gram8_checked : box25292_7_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_7_gram8_run box25292_7_gram8_left_eq box25292_7_gram8_right_eq box25292_7_gram9_checked box25292_7_gram16_checked

def box25292_7_gram0 : Tree 12 := .split 12 0x327142802180b67474838073985390539043827187612160 0 9 (-56072601478942) box25292_7_gram1 box25292_7_gram8
private theorem box25292_7_gram0_checked : box25292_7_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_7_start = true :=
  Tree.checkToFrom_split_eq box25292_7_gram0_run box25292_7_gram0_left_eq box25292_7_gram0_right_eq box25292_7_gram1_checked box25292_7_gram8_checked

def box25292_7 : CoherenceTree 12 := .box box25292_7_gram0

theorem box25292_7_checked : box25292_7.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box25292_7_gram0)
    box25292_7_start_eq box25292_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
