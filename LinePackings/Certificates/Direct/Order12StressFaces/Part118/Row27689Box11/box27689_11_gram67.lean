module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_11_gram67_run : box27689_11_gram39_right.bind (run row27689Orientation.signs 0 0x0) = box27689_11_gram39_right :=
  run_from_zero row27689Orientation.signs 0 box27689_11_gram39_right

private def box27689_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram39_right 0 0 1 7 (-47885108687235) false).map Grid.toRows)
private def box27689_11_gram67_left : Option (Grid 12) := box27689_11_gram67_leftRows.map Grid.ofRows
private theorem box27689_11_gram67_left_eq : splitChild? row27689Orientation.signs box27689_11_gram39_right 0 0 1 7 (-47885108687235) false = box27689_11_gram67_left := by decide +kernel

private def box27689_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram39_right 0 0 1 7 (-47885108687235) true).map Grid.toRows)
private def box27689_11_gram67_right : Option (Grid 12) := box27689_11_gram67_rightRows.map Grid.ofRows
private theorem box27689_11_gram67_right_eq : splitChild? row27689Orientation.signs box27689_11_gram39_right 0 0 1 7 (-47885108687235) true = box27689_11_gram67_right := by decide +kernel

private def box27689_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram67_left.bind (run row27689Orientation.signs 2 0x75a1a187))).map Grid.toRows)
private def box27689_11_gram68_run0 : Option (Grid 12) := box27689_11_gram68_run0Rows.map Grid.ofRows
private theorem box27689_11_gram68_run0_eq : (box27689_11_gram67_left.bind (run row27689Orientation.signs 2 0x75a1a187)) = box27689_11_gram68_run0 := by decide +kernel

private theorem box27689_11_gram68_run : box27689_11_gram67_left.bind (run row27689Orientation.signs 2 0x75a1a187) = box27689_11_gram68_run0 :=
  box27689_11_gram68_run0_eq

private def box27689_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram68_run0 0 0 3 7 (96597973334866) false).map Grid.toRows)
private def box27689_11_gram68_left : Option (Grid 12) := box27689_11_gram68_leftRows.map Grid.ofRows
private theorem box27689_11_gram68_left_eq : splitChild? row27689Orientation.signs box27689_11_gram68_run0 0 0 3 7 (96597973334866) false = box27689_11_gram68_left := by decide +kernel

private def box27689_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram68_run0 0 0 3 7 (96597973334866) true).map Grid.toRows)
private def box27689_11_gram68_right : Option (Grid 12) := box27689_11_gram68_rightRows.map Grid.ofRows
private theorem box27689_11_gram68_right_eq : splitChild? row27689Orientation.signs box27689_11_gram68_run0 0 0 3 7 (96597973334866) true = box27689_11_gram68_right := by decide +kernel

private def box27689_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram68_left.bind (run row27689Orientation.signs 6 0x5073705143a775a3a471a387))).map Grid.toRows)
private def box27689_11_gram69_run0 : Option (Grid 12) := box27689_11_gram69_run0Rows.map Grid.ofRows
private theorem box27689_11_gram69_run0_eq : (box27689_11_gram68_left.bind (run row27689Orientation.signs 6 0x5073705143a775a3a471a387)) = box27689_11_gram69_run0 := by decide +kernel

private theorem box27689_11_gram69_run : box27689_11_gram68_left.bind (run row27689Orientation.signs 6 0x5073705143a775a3a471a387) = box27689_11_gram69_run0 :=
  box27689_11_gram69_run0_eq

private def box27689_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram69_run0 0 0 1 7 (-59079677828304) false).map Grid.toRows)
private def box27689_11_gram69_left : Option (Grid 12) := box27689_11_gram69_leftRows.map Grid.ofRows
private theorem box27689_11_gram69_left_eq : splitChild? row27689Orientation.signs box27689_11_gram69_run0 0 0 1 7 (-59079677828304) false = box27689_11_gram69_left := by decide +kernel

private def box27689_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram69_run0 0 0 1 7 (-59079677828304) true).map Grid.toRows)
private def box27689_11_gram69_right : Option (Grid 12) := box27689_11_gram69_rightRows.map Grid.ofRows
private theorem box27689_11_gram69_right_eq : splitChild? row27689Orientation.signs box27689_11_gram69_run0 0 0 1 7 (-59079677828304) true = box27689_11_gram69_right := by decide +kernel

private def box27689_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram69_left.bind (run row27689Orientation.signs 8 0x857154717051503175a3867153718271))).map Grid.toRows)
private def box27689_11_gram70_run0 : Option (Grid 12) := box27689_11_gram70_run0Rows.map Grid.ofRows
private theorem box27689_11_gram70_run0_eq : (box27689_11_gram69_left.bind (run row27689Orientation.signs 8 0x857154717051503175a3867153718271)) = box27689_11_gram70_run0 := by decide +kernel

private theorem box27689_11_gram70_run : box27689_11_gram69_left.bind (run row27689Orientation.signs 8 0x857154717051503175a3867153718271) = box27689_11_gram70_run0 :=
  box27689_11_gram70_run0_eq

private def box27689_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram70_run0 0 0 3 7 (85435659266182) false).map Grid.toRows)
private def box27689_11_gram70_left : Option (Grid 12) := box27689_11_gram70_leftRows.map Grid.ofRows
private theorem box27689_11_gram70_left_eq : splitChild? row27689Orientation.signs box27689_11_gram70_run0 0 0 3 7 (85435659266182) false = box27689_11_gram70_left := by decide +kernel

private def box27689_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram70_run0 0 0 3 7 (85435659266182) true).map Grid.toRows)
private def box27689_11_gram70_right : Option (Grid 12) := box27689_11_gram70_rightRows.map Grid.ofRows
private theorem box27689_11_gram70_right_eq : splitChild? row27689Orientation.signs box27689_11_gram70_run0 0 0 3 7 (85435659266182) true = box27689_11_gram70_right := by decide +kernel

private def box27689_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram70_left.bind (run row27689Orientation.signs 32 0x81b66175b17475a3763276818621b4902180327063b88273b07286b15371b261705186213270b1766375617575a3b193b083827380735371705176216175762121803270b375617575a3b5738273807353717051327061a5b37575a353714031a387a187817391436372437170313270))).map Grid.toRows)
private def box27689_11_gram71_run0 : Option (Grid 12) := box27689_11_gram71_run0Rows.map Grid.ofRows
private theorem box27689_11_gram71_run0_eq : (box27689_11_gram70_left.bind (run row27689Orientation.signs 32 0x81b66175b17475a3763276818621b4902180327063b88273b07286b15371b261705186213270b1766375617575a3b193b083827380735371705176216175762121803270b375617575a3b5738273807353717051327061a5b37575a353714031a387a187817391436372437170313270)) = box27689_11_gram71_run0 := by decide +kernel

private def box27689_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram71_run0.bind (run row27689Orientation.signs 24 0x81b66175b17475a3763276818621b4902180327063b88273b07286b15371b261705186213270b1766375617575a3b193))).map Grid.toRows)
private def box27689_11_gram71_run32 : Option (Grid 12) := box27689_11_gram71_run32Rows.map Grid.ofRows
private theorem box27689_11_gram71_run32_eq : (box27689_11_gram71_run0.bind (run row27689Orientation.signs 24 0x81b66175b17475a3763276818621b4902180327063b88273b07286b15371b261705186213270b1766375617575a3b193)) = box27689_11_gram71_run32 := by decide +kernel

private theorem box27689_11_gram71_run : box27689_11_gram70_left.bind (run row27689Orientation.signs 56 0x81b66175b17475a3763276818621b4902180327063b88273b07286b15371b261705186213270b1766375617575a3b193b083827380735371705176216175762121803270b375617575a3b5738273807353717051327061a5b37575a353714031a387a187817391436372437170313270) = box27689_11_gram71_run32 :=
  run_from_eq row27689Orientation.signs 32 24 0x81b66175b17475a3763276818621b4902180327063b88273b07286b15371b261705186213270b1766375617575a3b193b083827380735371705176216175762121803270b375617575a3b5738273807353717051327061a5b37575a353714031a387a187817391436372437170313270 box27689_11_gram71_run0_eq (box27689_11_gram71_run32_eq)

def box27689_11_gram71 : Tree 12 := .close 56 0x81b66175b17475a3763276818621b4902180327063b88273b07286b15371b261705186213270b1766375617575a3b193b083827380735371705176216175762121803270b375617575a3b5738273807353717051327061a5b37575a353714031a387a187817391436372437170313270
private theorem box27689_11_gram71_checked : box27689_11_gram71.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram70_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram71_run (by decide +kernel)

private def box27689_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram70_right.bind (run row27689Orientation.signs 32 0x81b66175b1939143b372b781b281b26143518621762121803270b176617575a3b19382738073547153717051762132a02180b3756175618475a3b573a2738273a073807384715371a05170513270a387a187648575a38573817391435371437132717031))).map Grid.toRows)
private def box27689_11_gram72_run0 : Option (Grid 12) := box27689_11_gram72_run0Rows.map Grid.ofRows
private theorem box27689_11_gram72_run0_eq : (box27689_11_gram70_right.bind (run row27689Orientation.signs 32 0x81b66175b1939143b372b781b281b26143518621762121803270b176617575a3b19382738073547153717051762132a02180b3756175618475a3b573a2738273a073807384715371a05170513270a387a187648575a38573817391435371437132717031)) = box27689_11_gram72_run0 := by decide +kernel

private def box27689_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram72_run0.bind (run row27689Orientation.signs 18 0x81b66175b1939143b372b781b281b26143518621762121803270b176617575a3b1938273))).map Grid.toRows)
private def box27689_11_gram72_run32 : Option (Grid 12) := box27689_11_gram72_run32Rows.map Grid.ofRows
private theorem box27689_11_gram72_run32_eq : (box27689_11_gram72_run0.bind (run row27689Orientation.signs 18 0x81b66175b1939143b372b781b281b26143518621762121803270b176617575a3b1938273)) = box27689_11_gram72_run32 := by decide +kernel

private theorem box27689_11_gram72_run : box27689_11_gram70_right.bind (run row27689Orientation.signs 50 0x81b66175b1939143b372b781b281b26143518621762121803270b176617575a3b19382738073547153717051762132a02180b3756175618475a3b573a2738273a073807384715371a05170513270a387a187648575a38573817391435371437132717031) = box27689_11_gram72_run32 :=
  run_from_eq row27689Orientation.signs 32 18 0x81b66175b1939143b372b781b281b26143518621762121803270b176617575a3b19382738073547153717051762132a02180b3756175618475a3b573a2738273a073807384715371a05170513270a387a187648575a38573817391435371437132717031 box27689_11_gram72_run0_eq (box27689_11_gram72_run32_eq)

def box27689_11_gram72 : Tree 12 := .close 50 0x81b66175b1939143b372b781b281b26143518621762121803270b176617575a3b19382738073547153717051762132a02180b3756175618475a3b573a2738273a073807384715371a05170513270a387a187648575a38573817391435371437132717031
private theorem box27689_11_gram72_checked : box27689_11_gram72.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram72_run (by decide +kernel)

def box27689_11_gram70 : Tree 12 := .split 8 0x857154717051503175a3867153718271 3 7 (85435659266182) box27689_11_gram71 box27689_11_gram72
private theorem box27689_11_gram70_checked : box27689_11_gram70.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram70_run box27689_11_gram70_left_eq box27689_11_gram70_right_eq box27689_11_gram71_checked box27689_11_gram72_checked

private def box27689_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram69_right.bind (run row27689Orientation.signs 7 0xb375b175b573b37575a3b5735371))).map Grid.toRows)
private def box27689_11_gram73_run0 : Option (Grid 12) := box27689_11_gram73_run0Rows.map Grid.ofRows
private theorem box27689_11_gram73_run0_eq : (box27689_11_gram69_right.bind (run row27689Orientation.signs 7 0xb375b175b573b37575a3b5735371)) = box27689_11_gram73_run0 := by decide +kernel

private theorem box27689_11_gram73_run : box27689_11_gram69_right.bind (run row27689Orientation.signs 7 0xb375b175b573b37575a3b5735371) = box27689_11_gram73_run0 :=
  box27689_11_gram73_run0_eq

private def box27689_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram73_run0 0 0 3 7 (85435659266182) false).map Grid.toRows)
private def box27689_11_gram73_left : Option (Grid 12) := box27689_11_gram73_leftRows.map Grid.ofRows
private theorem box27689_11_gram73_left_eq : splitChild? row27689Orientation.signs box27689_11_gram73_run0 0 0 3 7 (85435659266182) false = box27689_11_gram73_left := by decide +kernel

private def box27689_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram73_run0 0 0 3 7 (85435659266182) true).map Grid.toRows)
private def box27689_11_gram73_right : Option (Grid 12) := box27689_11_gram73_rightRows.map Grid.ofRows
private theorem box27689_11_gram73_right_eq : splitChild? row27689Orientation.signs box27689_11_gram73_run0 0 0 3 7 (85435659266182) true = box27689_11_gram73_right := by decide +kernel

private def box27689_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram73_left.bind (run row27689Orientation.signs 32 0x70b6b0846083807370b2b0726072763286b176b1b781b261b49063b8b1766175b184b072763286b1b7817681b261b49063b8b17663756175b193b083b07286b1b781b371b26186217621b176617575a353717621617575a353717621617575a361a58273b17321736372537140313270b387a387a18781738073914343717031))).map Grid.toRows)
private def box27689_11_gram74_run0 : Option (Grid 12) := box27689_11_gram74_run0Rows.map Grid.ofRows
private theorem box27689_11_gram74_run0_eq : (box27689_11_gram73_left.bind (run row27689Orientation.signs 32 0x70b6b0846083807370b2b0726072763286b176b1b781b261b49063b8b1766175b184b072763286b1b7817681b261b49063b8b17663756175b193b083b07286b1b781b371b26186217621b176617575a353717621617575a353717621617575a361a58273b17321736372537140313270b387a387a18781738073914343717031)) = box27689_11_gram74_run0 := by decide +kernel

private def box27689_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram74_run0.bind (run row27689Orientation.signs 32 0x70b6b0846083807370b2b0726072763286b176b1b781b261b49063b8b1766175b184b072763286b1b7817681b261b49063b8b17663756175b193b083b07286b1))).map Grid.toRows)
private def box27689_11_gram74_run32 : Option (Grid 12) := box27689_11_gram74_run32Rows.map Grid.ofRows
private theorem box27689_11_gram74_run32_eq : (box27689_11_gram74_run0.bind (run row27689Orientation.signs 32 0x70b6b0846083807370b2b0726072763286b176b1b781b261b49063b8b1766175b184b072763286b1b7817681b261b49063b8b17663756175b193b083b07286b1)) = box27689_11_gram74_run32 := by decide +kernel

private theorem box27689_11_gram74_run : box27689_11_gram73_left.bind (run row27689Orientation.signs 64 0x70b6b0846083807370b2b0726072763286b176b1b781b261b49063b8b1766175b184b072763286b1b7817681b261b49063b8b17663756175b193b083b07286b1b781b371b26186217621b176617575a353717621617575a353717621617575a361a58273b17321736372537140313270b387a387a18781738073914343717031) = box27689_11_gram74_run32 :=
  run_from_eq row27689Orientation.signs 32 32 0x70b6b0846083807370b2b0726072763286b176b1b781b261b49063b8b1766175b184b072763286b1b7817681b261b49063b8b17663756175b193b083b07286b1b781b371b26186217621b176617575a353717621617575a353717621617575a361a58273b17321736372537140313270b387a387a18781738073914343717031 box27689_11_gram74_run0_eq (box27689_11_gram74_run32_eq)

def box27689_11_gram74 : Tree 12 := .close 64 0x70b6b0846083807370b2b0726072763286b176b1b781b261b49063b8b1766175b184b072763286b1b7817681b261b49063b8b17663756175b193b083b07286b1b781b371b26186217621b176617575a353717621617575a353717621617575a361a58273b17321736372537140313270b387a387a18781738073914343717031
private theorem box27689_11_gram74_checked : box27689_11_gram74.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram74_run (by decide +kernel)

private def box27689_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram73_right.bind (run row27689Orientation.signs 32 0xb07470b2b072b781b26121b0b490b176617575a3b193b083b072b781b281b3715371b261705176212180b176617575a380735371705176212180617575a3807353717051503161a575a382735371827140313270a387a18775a3b17381739143537143717031))).map Grid.toRows)
private def box27689_11_gram75_run0 : Option (Grid 12) := box27689_11_gram75_run0Rows.map Grid.ofRows
private theorem box27689_11_gram75_run0_eq : (box27689_11_gram73_right.bind (run row27689Orientation.signs 32 0xb07470b2b072b781b26121b0b490b176617575a3b193b083b072b781b281b3715371b261705176212180b176617575a380735371705176212180617575a3807353717051503161a575a382735371827140313270a387a18775a3b17381739143537143717031)) = box27689_11_gram75_run0 := by decide +kernel

private def box27689_11_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram75_run0.bind (run row27689Orientation.signs 19 0xb07470b2b072b781b26121b0b490b176617575a3b193b083b072b781b281b3715371b2617051))).map Grid.toRows)
private def box27689_11_gram75_run32 : Option (Grid 12) := box27689_11_gram75_run32Rows.map Grid.ofRows
private theorem box27689_11_gram75_run32_eq : (box27689_11_gram75_run0.bind (run row27689Orientation.signs 19 0xb07470b2b072b781b26121b0b490b176617575a3b193b083b072b781b281b3715371b2617051)) = box27689_11_gram75_run32 := by decide +kernel

private theorem box27689_11_gram75_run : box27689_11_gram73_right.bind (run row27689Orientation.signs 51 0xb07470b2b072b781b26121b0b490b176617575a3b193b083b072b781b281b3715371b261705176212180b176617575a380735371705176212180617575a3807353717051503161a575a382735371827140313270a387a18775a3b17381739143537143717031) = box27689_11_gram75_run32 :=
  run_from_eq row27689Orientation.signs 32 19 0xb07470b2b072b781b26121b0b490b176617575a3b193b083b072b781b281b3715371b261705176212180b176617575a380735371705176212180617575a3807353717051503161a575a382735371827140313270a387a18775a3b17381739143537143717031 box27689_11_gram75_run0_eq (box27689_11_gram75_run32_eq)

def box27689_11_gram75 : Tree 12 := .close 51 0xb07470b2b072b781b26121b0b490b176617575a3b193b083b072b781b281b3715371b261705176212180b176617575a380735371705176212180617575a3807353717051503161a575a382735371827140313270a387a18775a3b17381739143537143717031
private theorem box27689_11_gram75_checked : box27689_11_gram75.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram75_run (by decide +kernel)

def box27689_11_gram73 : Tree 12 := .split 7 0xb375b175b573b37575a3b5735371 3 7 (85435659266182) box27689_11_gram74 box27689_11_gram75
private theorem box27689_11_gram73_checked : box27689_11_gram73.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram73_run box27689_11_gram73_left_eq box27689_11_gram73_right_eq box27689_11_gram74_checked box27689_11_gram75_checked

def box27689_11_gram69 : Tree 12 := .split 6 0x5073705143a775a3a471a387 1 7 (-59079677828304) box27689_11_gram70 box27689_11_gram73
private theorem box27689_11_gram69_checked : box27689_11_gram69.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram69_run box27689_11_gram69_left_eq box27689_11_gram69_right_eq box27689_11_gram70_checked box27689_11_gram73_checked

private def box27689_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram68_right.bind (run row27689Orientation.signs 3 0x507375a3a387))).map Grid.toRows)
private def box27689_11_gram76_run0 : Option (Grid 12) := box27689_11_gram76_run0Rows.map Grid.ofRows
private theorem box27689_11_gram76_run0_eq : (box27689_11_gram68_right.bind (run row27689Orientation.signs 3 0x507375a3a387)) = box27689_11_gram76_run0 := by decide +kernel

private theorem box27689_11_gram76_run : box27689_11_gram68_right.bind (run row27689Orientation.signs 3 0x507375a3a387) = box27689_11_gram76_run0 :=
  box27689_11_gram76_run0_eq

private def box27689_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram76_run0 0 0 1 7 (-59079677828304) false).map Grid.toRows)
private def box27689_11_gram76_left : Option (Grid 12) := box27689_11_gram76_leftRows.map Grid.ofRows
private theorem box27689_11_gram76_left_eq : splitChild? row27689Orientation.signs box27689_11_gram76_run0 0 0 1 7 (-59079677828304) false = box27689_11_gram76_left := by decide +kernel

private def box27689_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram76_run0 0 0 1 7 (-59079677828304) true).map Grid.toRows)
private def box27689_11_gram76_right : Option (Grid 12) := box27689_11_gram76_rightRows.map Grid.ofRows
private theorem box27689_11_gram76_right_eq : splitChild? row27689Orientation.signs box27689_11_gram76_run0 0 0 1 7 (-59079677828304) true = box27689_11_gram76_right := by decide +kernel

private def box27689_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram76_left.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_11_gram77_run0 : Option (Grid 12) := box27689_11_gram77_run0Rows.map Grid.ofRows
private theorem box27689_11_gram77_run0_eq : (box27689_11_gram76_left.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_11_gram77_run0 := by decide +kernel

private theorem box27689_11_gram77_run : box27689_11_gram76_left.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_11_gram77_run0 :=
  box27689_11_gram77_run0_eq

def box27689_11_gram77 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_11_gram77_checked : box27689_11_gram77.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram77_run (by decide +kernel)

private def box27689_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram76_right.bind (run row27689Orientation.signs 8 0x8271435170519541503175a354715371))).map Grid.toRows)
private def box27689_11_gram78_run0 : Option (Grid 12) := box27689_11_gram78_run0Rows.map Grid.ofRows
private theorem box27689_11_gram78_run0_eq : (box27689_11_gram76_right.bind (run row27689Orientation.signs 8 0x8271435170519541503175a354715371)) = box27689_11_gram78_run0 := by decide +kernel

private theorem box27689_11_gram78_run : box27689_11_gram76_right.bind (run row27689Orientation.signs 8 0x8271435170519541503175a354715371) = box27689_11_gram78_run0 :=
  box27689_11_gram78_run0_eq

private def box27689_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram78_run0 0 0 3 7 (107760287403550) false).map Grid.toRows)
private def box27689_11_gram78_left : Option (Grid 12) := box27689_11_gram78_leftRows.map Grid.ofRows
private theorem box27689_11_gram78_left_eq : splitChild? row27689Orientation.signs box27689_11_gram78_run0 0 0 3 7 (107760287403550) false = box27689_11_gram78_left := by decide +kernel

private def box27689_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram78_run0 0 0 3 7 (107760287403550) true).map Grid.toRows)
private def box27689_11_gram78_right : Option (Grid 12) := box27689_11_gram78_rightRows.map Grid.ofRows
private theorem box27689_11_gram78_right_eq : splitChild? row27689Orientation.signs box27689_11_gram78_run0 0 0 3 7 (107760287403550) true = box27689_11_gram78_right := by decide +kernel

private def box27689_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram78_left.bind (run row27689Orientation.signs 32 0x85b995b8b57695a375a3b57385738571537176212180a9409840617575a3a073807353718271a451a051705140312180a387a18761a575a398738273a173817380735371437170313270))).map Grid.toRows)
private def box27689_11_gram79_run0 : Option (Grid 12) := box27689_11_gram79_run0Rows.map Grid.ofRows
private theorem box27689_11_gram79_run0_eq : (box27689_11_gram78_left.bind (run row27689Orientation.signs 32 0x85b995b8b57695a375a3b57385738571537176212180a9409840617575a3a073807353718271a451a051705140312180a387a18761a575a398738273a173817380735371437170313270)) = box27689_11_gram79_run0 := by decide +kernel

private def box27689_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram79_run0.bind (run row27689Orientation.signs 5 0x85b995b8b57695a375a3))).map Grid.toRows)
private def box27689_11_gram79_run32 : Option (Grid 12) := box27689_11_gram79_run32Rows.map Grid.ofRows
private theorem box27689_11_gram79_run32_eq : (box27689_11_gram79_run0.bind (run row27689Orientation.signs 5 0x85b995b8b57695a375a3)) = box27689_11_gram79_run32 := by decide +kernel

private theorem box27689_11_gram79_run : box27689_11_gram78_left.bind (run row27689Orientation.signs 37 0x85b995b8b57695a375a3b57385738571537176212180a9409840617575a3a073807353718271a451a051705140312180a387a18761a575a398738273a173817380735371437170313270) = box27689_11_gram79_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0x85b995b8b57695a375a3b57385738571537176212180a9409840617575a3a073807353718271a451a051705140312180a387a18761a575a398738273a173817380735371437170313270 box27689_11_gram79_run0_eq (box27689_11_gram79_run32_eq)

def box27689_11_gram79 : Tree 12 := .close 37 0x85b995b8b57695a375a3b57385738571537176212180a9409840617575a3a073807353718271a451a051705140312180a387a18761a575a398738273a173817380735371437170313270
private theorem box27689_11_gram79_checked : box27689_11_gram79.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram79_run (by decide +kernel)

private def box27689_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram78_right.bind (run row27689Orientation.signs 3 0x73a553717531))).map Grid.toRows)
private def box27689_11_gram80_run0 : Option (Grid 12) := box27689_11_gram80_run0Rows.map Grid.ofRows
private theorem box27689_11_gram80_run0_eq : (box27689_11_gram78_right.bind (run row27689Orientation.signs 3 0x73a553717531)) = box27689_11_gram80_run0 := by decide +kernel

private theorem box27689_11_gram80_run : box27689_11_gram78_right.bind (run row27689Orientation.signs 3 0x73a553717531) = box27689_11_gram80_run0 :=
  box27689_11_gram80_run0_eq

def box27689_11_gram80 : Tree 12 := .close 3 0x73a553717531
private theorem box27689_11_gram80_checked : box27689_11_gram80.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram80_run (by decide +kernel)

def box27689_11_gram78 : Tree 12 := .split 8 0x8271435170519541503175a354715371 3 7 (107760287403550) box27689_11_gram79 box27689_11_gram80
private theorem box27689_11_gram78_checked : box27689_11_gram78.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram78_run box27689_11_gram78_left_eq box27689_11_gram78_right_eq box27689_11_gram79_checked box27689_11_gram80_checked

def box27689_11_gram76 : Tree 12 := .split 3 0x507375a3a387 1 7 (-59079677828304) box27689_11_gram77 box27689_11_gram78
private theorem box27689_11_gram76_checked : box27689_11_gram76.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram76_run box27689_11_gram76_left_eq box27689_11_gram76_right_eq box27689_11_gram77_checked box27689_11_gram78_checked

def box27689_11_gram68 : Tree 12 := .split 2 0x75a1a187 3 7 (96597973334866) box27689_11_gram69 box27689_11_gram76
private theorem box27689_11_gram68_checked : box27689_11_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram68_run box27689_11_gram68_left_eq box27689_11_gram68_right_eq box27689_11_gram69_checked box27689_11_gram76_checked

private def box27689_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram67_right.bind (run row27689Orientation.signs 2 0x75a1a187))).map Grid.toRows)
private def box27689_11_gram81_run0 : Option (Grid 12) := box27689_11_gram81_run0Rows.map Grid.ofRows
private theorem box27689_11_gram81_run0_eq : (box27689_11_gram67_right.bind (run row27689Orientation.signs 2 0x75a1a187)) = box27689_11_gram81_run0 := by decide +kernel

private theorem box27689_11_gram81_run : box27689_11_gram67_right.bind (run row27689Orientation.signs 2 0x75a1a187) = box27689_11_gram81_run0 :=
  box27689_11_gram81_run0_eq

private def box27689_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram81_run0 0 0 3 7 (96597973334866) false).map Grid.toRows)
private def box27689_11_gram81_left : Option (Grid 12) := box27689_11_gram81_leftRows.map Grid.ofRows
private theorem box27689_11_gram81_left_eq : splitChild? row27689Orientation.signs box27689_11_gram81_run0 0 0 3 7 (96597973334866) false = box27689_11_gram81_left := by decide +kernel

private def box27689_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram81_run0 0 0 3 7 (96597973334866) true).map Grid.toRows)
private def box27689_11_gram81_right : Option (Grid 12) := box27689_11_gram81_rightRows.map Grid.ofRows
private theorem box27689_11_gram81_right_eq : splitChild? row27689Orientation.signs box27689_11_gram81_run0 0 0 3 7 (96597973334866) true = box27689_11_gram81_right := by decide +kernel

private def box27689_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram81_left.bind (run row27689Orientation.signs 5 0x43a7b573a47175a3a387))).map Grid.toRows)
private def box27689_11_gram82_run0 : Option (Grid 12) := box27689_11_gram82_run0Rows.map Grid.ofRows
private theorem box27689_11_gram82_run0_eq : (box27689_11_gram81_left.bind (run row27689Orientation.signs 5 0x43a7b573a47175a3a387)) = box27689_11_gram82_run0 := by decide +kernel

private theorem box27689_11_gram82_run : box27689_11_gram81_left.bind (run row27689Orientation.signs 5 0x43a7b573a47175a3a387) = box27689_11_gram82_run0 :=
  box27689_11_gram82_run0_eq

private def box27689_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram82_run0 0 0 1 7 (-36690539546167) false).map Grid.toRows)
private def box27689_11_gram82_left : Option (Grid 12) := box27689_11_gram82_leftRows.map Grid.ofRows
private theorem box27689_11_gram82_left_eq : splitChild? row27689Orientation.signs box27689_11_gram82_run0 0 0 1 7 (-36690539546167) false = box27689_11_gram82_left := by decide +kernel

private def box27689_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram82_run0 0 0 1 7 (-36690539546167) true).map Grid.toRows)
private def box27689_11_gram82_right : Option (Grid 12) := box27689_11_gram82_rightRows.map Grid.ofRows
private theorem box27689_11_gram82_right_eq : splitChild? row27689Orientation.signs box27689_11_gram82_run0 0 0 1 7 (-36690539546167) true = box27689_11_gram82_right := by decide +kernel

private def box27689_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram82_left.bind (run row27689Orientation.signs 13 0xa05170515031537161a5a187b375b17575a38173507353717031))).map Grid.toRows)
private def box27689_11_gram83_run0 : Option (Grid 12) := box27689_11_gram83_run0Rows.map Grid.ofRows
private theorem box27689_11_gram83_run0_eq : (box27689_11_gram82_left.bind (run row27689Orientation.signs 13 0xa05170515031537161a5a187b375b17575a38173507353717031)) = box27689_11_gram83_run0 := by decide +kernel

private theorem box27689_11_gram83_run : box27689_11_gram82_left.bind (run row27689Orientation.signs 13 0xa05170515031537161a5a187b375b17575a38173507353717031) = box27689_11_gram83_run0 :=
  box27689_11_gram83_run0_eq

private def box27689_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram83_run0 0 0 3 7 (85435659266182) false).map Grid.toRows)
private def box27689_11_gram83_left : Option (Grid 12) := box27689_11_gram83_leftRows.map Grid.ofRows
private theorem box27689_11_gram83_left_eq : splitChild? row27689Orientation.signs box27689_11_gram83_run0 0 0 3 7 (85435659266182) false = box27689_11_gram83_left := by decide +kernel

private def box27689_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram83_run0 0 0 3 7 (85435659266182) true).map Grid.toRows)
private def box27689_11_gram83_right : Option (Grid 12) := box27689_11_gram83_rightRows.map Grid.ofRows
private theorem box27689_11_gram83_right_eq : splitChild? row27689Orientation.signs box27689_11_gram83_run0 0 0 3 7 (85435659266182) true = box27689_11_gram83_right := by decide +kernel

private def box27689_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram83_left.bind (run row27689Orientation.signs 32 0xb76575a3b57353a2b5627652b781b37152b6b176617575a352a3b573a273b5625371762132a0b2a8b375b175617575a352a3ba73a27382735273b1732173a073537132a0a387b37575a3b573a2738173a073537170313270))).map Grid.toRows)
private def box27689_11_gram84_run0 : Option (Grid 12) := box27689_11_gram84_run0Rows.map Grid.ofRows
private theorem box27689_11_gram84_run0_eq : (box27689_11_gram83_left.bind (run row27689Orientation.signs 32 0xb76575a3b57353a2b5627652b781b37152b6b176617575a352a3b573a273b5625371762132a0b2a8b375b175617575a352a3ba73a27382735273b1732173a073537132a0a387b37575a3b573a2738173a073537170313270)) = box27689_11_gram84_run0 := by decide +kernel

private def box27689_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram84_run0.bind (run row27689Orientation.signs 12 0xb76575a3b57353a2b5627652b781b37152b6b176617575a3))).map Grid.toRows)
private def box27689_11_gram84_run32 : Option (Grid 12) := box27689_11_gram84_run32Rows.map Grid.ofRows
private theorem box27689_11_gram84_run32_eq : (box27689_11_gram84_run0.bind (run row27689Orientation.signs 12 0xb76575a3b57353a2b5627652b781b37152b6b176617575a3)) = box27689_11_gram84_run32 := by decide +kernel

private theorem box27689_11_gram84_run : box27689_11_gram83_left.bind (run row27689Orientation.signs 44 0xb76575a3b57353a2b5627652b781b37152b6b176617575a352a3b573a273b5625371762132a0b2a8b375b175617575a352a3ba73a27382735273b1732173a073537132a0a387b37575a3b573a2738173a073537170313270) = box27689_11_gram84_run32 :=
  run_from_eq row27689Orientation.signs 32 12 0xb76575a3b57353a2b5627652b781b37152b6b176617575a352a3b573a273b5625371762132a0b2a8b375b175617575a352a3ba73a27382735273b1732173a073537132a0a387b37575a3b573a2738173a073537170313270 box27689_11_gram84_run0_eq (box27689_11_gram84_run32_eq)

def box27689_11_gram84 : Tree 12 := .close 44 0xb76575a3b57353a2b5627652b781b37152b6b176617575a352a3b573a273b5625371762132a0b2a8b375b175617575a352a3ba73a27382735273b1732173a073537132a0a387b37575a3b573a2738173a073537170313270
private theorem box27689_11_gram84_checked : box27689_11_gram84.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram84_run (by decide +kernel)

private def box27689_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram83_right.bind (run row27689Orientation.signs 32 0xb084807370b2b072b781b261b490b176617575a3b0838073b072b7815371b2617621b176b375b175617575a32173537176213270617575a321737051503140313270a387b1738173537143717031))).map Grid.toRows)
private def box27689_11_gram85_run0 : Option (Grid 12) := box27689_11_gram85_run0Rows.map Grid.ofRows
private theorem box27689_11_gram85_run0_eq : (box27689_11_gram83_right.bind (run row27689Orientation.signs 32 0xb084807370b2b072b781b261b490b176617575a3b0838073b072b7815371b2617621b176b375b175617575a32173537176213270617575a321737051503140313270a387b1738173537143717031)) = box27689_11_gram85_run0 := by decide +kernel

private def box27689_11_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram85_run0.bind (run row27689Orientation.signs 7 0xb084807370b2b072b781b261b490))).map Grid.toRows)
private def box27689_11_gram85_run32 : Option (Grid 12) := box27689_11_gram85_run32Rows.map Grid.ofRows
private theorem box27689_11_gram85_run32_eq : (box27689_11_gram85_run0.bind (run row27689Orientation.signs 7 0xb084807370b2b072b781b261b490)) = box27689_11_gram85_run32 := by decide +kernel

private theorem box27689_11_gram85_run : box27689_11_gram83_right.bind (run row27689Orientation.signs 39 0xb084807370b2b072b781b261b490b176617575a3b0838073b072b7815371b2617621b176b375b175617575a32173537176213270617575a321737051503140313270a387b1738173537143717031) = box27689_11_gram85_run32 :=
  run_from_eq row27689Orientation.signs 32 7 0xb084807370b2b072b781b261b490b176617575a3b0838073b072b7815371b2617621b176b375b175617575a32173537176213270617575a321737051503140313270a387b1738173537143717031 box27689_11_gram85_run0_eq (box27689_11_gram85_run32_eq)

def box27689_11_gram85 : Tree 12 := .close 39 0xb084807370b2b072b781b261b490b176617575a3b0838073b072b7815371b2617621b176b375b175617575a32173537176213270617575a321737051503140313270a387b1738173537143717031
private theorem box27689_11_gram85_checked : box27689_11_gram85.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram85_run (by decide +kernel)

def box27689_11_gram83 : Tree 12 := .split 13 0xa05170515031537161a5a187b375b17575a38173507353717031 3 7 (85435659266182) box27689_11_gram84 box27689_11_gram85
private theorem box27689_11_gram83_checked : box27689_11_gram83.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram83_run box27689_11_gram83_left_eq box27689_11_gram83_right_eq box27689_11_gram84_checked box27689_11_gram85_checked

private def box27689_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram82_right.bind (run row27689Orientation.signs 2 0x71838174))).map Grid.toRows)
private def box27689_11_gram86_run0 : Option (Grid 12) := box27689_11_gram86_run0Rows.map Grid.ofRows
private theorem box27689_11_gram86_run0_eq : (box27689_11_gram82_right.bind (run row27689Orientation.signs 2 0x71838174)) = box27689_11_gram86_run0 := by decide +kernel

private theorem box27689_11_gram86_run : box27689_11_gram82_right.bind (run row27689Orientation.signs 2 0x71838174) = box27689_11_gram86_run0 :=
  box27689_11_gram86_run0_eq

def box27689_11_gram86 : Tree 12 := .close 2 0x71838174
private theorem box27689_11_gram86_checked : box27689_11_gram86.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram86_run (by decide +kernel)

def box27689_11_gram82 : Tree 12 := .split 5 0x43a7b573a47175a3a387 1 7 (-36690539546167) box27689_11_gram83 box27689_11_gram86
private theorem box27689_11_gram82_checked : box27689_11_gram82.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram82_run box27689_11_gram82_left_eq box27689_11_gram82_right_eq box27689_11_gram83_checked box27689_11_gram86_checked

private def box27689_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram81_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_11_gram87_run0 : Option (Grid 12) := box27689_11_gram87_run0Rows.map Grid.ofRows
private theorem box27689_11_gram87_run0_eq : (box27689_11_gram81_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_11_gram87_run0 := by decide +kernel

private theorem box27689_11_gram87_run : box27689_11_gram81_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_11_gram87_run0 :=
  box27689_11_gram87_run0_eq

private def box27689_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram87_run0 0 0 1 7 (-36690539546167) false).map Grid.toRows)
private def box27689_11_gram87_left : Option (Grid 12) := box27689_11_gram87_leftRows.map Grid.ofRows
private theorem box27689_11_gram87_left_eq : splitChild? row27689Orientation.signs box27689_11_gram87_run0 0 0 1 7 (-36690539546167) false = box27689_11_gram87_left := by decide +kernel

private def box27689_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram87_run0 0 0 1 7 (-36690539546167) true).map Grid.toRows)
private def box27689_11_gram87_right : Option (Grid 12) := box27689_11_gram87_rightRows.map Grid.ofRows
private theorem box27689_11_gram87_right_eq : splitChild? row27689Orientation.signs box27689_11_gram87_run0 0 0 1 7 (-36690539546167) true = box27689_11_gram87_right := by decide +kernel

private def box27689_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram87_left.bind (run row27689Orientation.signs 18 0xb193b37575a353714351327061a575a3b57354715371a18775a381739143504343717031))).map Grid.toRows)
private def box27689_11_gram88_run0 : Option (Grid 12) := box27689_11_gram88_run0Rows.map Grid.ofRows
private theorem box27689_11_gram88_run0_eq : (box27689_11_gram87_left.bind (run row27689Orientation.signs 18 0xb193b37575a353714351327061a575a3b57354715371a18775a381739143504343717031)) = box27689_11_gram88_run0 := by decide +kernel

private theorem box27689_11_gram88_run : box27689_11_gram87_left.bind (run row27689Orientation.signs 18 0xb193b37575a353714351327061a575a3b57354715371a18775a381739143504343717031) = box27689_11_gram88_run0 :=
  box27689_11_gram88_run0_eq

private def box27689_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram88_run0 0 0 3 7 (107760287403550) false).map Grid.toRows)
private def box27689_11_gram88_left : Option (Grid 12) := box27689_11_gram88_leftRows.map Grid.ofRows
private theorem box27689_11_gram88_left_eq : splitChild? row27689Orientation.signs box27689_11_gram88_run0 0 0 3 7 (107760287403550) false = box27689_11_gram88_left := by decide +kernel

private def box27689_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram88_run0 0 0 3 7 (107760287403550) true).map Grid.toRows)
private def box27689_11_gram88_right : Option (Grid 12) := box27689_11_gram88_rightRows.map Grid.ofRows
private theorem box27689_11_gram88_right_eq : splitChild? row27689Orientation.signs box27689_11_gram88_run0 0 0 3 7 (107760287403550) true = box27689_11_gram88_right := by decide +kernel

private def box27689_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram88_left.bind (run row27689Orientation.signs 29 0x40b9b072b781b481b261b176617575a3b08353717621617575a3b173537140312180a387b37575a3b57382738173807353714371827170313270))).map Grid.toRows)
private def box27689_11_gram89_run0 : Option (Grid 12) := box27689_11_gram89_run0Rows.map Grid.ofRows
private theorem box27689_11_gram89_run0_eq : (box27689_11_gram88_left.bind (run row27689Orientation.signs 29 0x40b9b072b781b481b261b176617575a3b08353717621617575a3b173537140312180a387b37575a3b57382738173807353714371827170313270)) = box27689_11_gram89_run0 := by decide +kernel

private theorem box27689_11_gram89_run : box27689_11_gram88_left.bind (run row27689Orientation.signs 29 0x40b9b072b781b481b261b176617575a3b08353717621617575a3b173537140312180a387b37575a3b57382738173807353714371827170313270) = box27689_11_gram89_run0 :=
  box27689_11_gram89_run0_eq

def box27689_11_gram89 : Tree 12 := .close 29 0x40b9b072b781b481b261b176617575a3b08353717621617575a3b173537140312180a387b37575a3b57382738173807353714371827170313270
private theorem box27689_11_gram89_checked : box27689_11_gram89.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram88_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram89_run (by decide +kernel)

private def box27689_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram88_right.bind (run row27689Orientation.signs 32 0x53b995b885a7b59798b695b6b5769675b37597a395a375a3b57385739843b562b2815371827152714351862176212180a9409840617575a354a3b193a043a471847153718271a05195415031403176212180a387a187b375b175a17575a38273817380735371437182717031))).map Grid.toRows)
private def box27689_11_gram90_run0 : Option (Grid 12) := box27689_11_gram90_run0Rows.map Grid.ofRows
private theorem box27689_11_gram90_run0_eq : (box27689_11_gram88_right.bind (run row27689Orientation.signs 32 0x53b995b885a7b59798b695b6b5769675b37597a395a375a3b57385739843b562b2815371827152714351862176212180a9409840617575a354a3b193a043a471847153718271a05195415031403176212180a387a187b375b175a17575a38273817380735371437182717031)) = box27689_11_gram90_run0 := by decide +kernel

private def box27689_11_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram90_run0.bind (run row27689Orientation.signs 22 0x53b995b885a7b59798b695b6b5769675b37597a395a375a3b57385739843b562b28153718271527143518621))).map Grid.toRows)
private def box27689_11_gram90_run32 : Option (Grid 12) := box27689_11_gram90_run32Rows.map Grid.ofRows
private theorem box27689_11_gram90_run32_eq : (box27689_11_gram90_run0.bind (run row27689Orientation.signs 22 0x53b995b885a7b59798b695b6b5769675b37597a395a375a3b57385739843b562b28153718271527143518621)) = box27689_11_gram90_run32 := by decide +kernel

private theorem box27689_11_gram90_run : box27689_11_gram88_right.bind (run row27689Orientation.signs 54 0x53b995b885a7b59798b695b6b5769675b37597a395a375a3b57385739843b562b2815371827152714351862176212180a9409840617575a354a3b193a043a471847153718271a05195415031403176212180a387a187b375b175a17575a38273817380735371437182717031) = box27689_11_gram90_run32 :=
  run_from_eq row27689Orientation.signs 32 22 0x53b995b885a7b59798b695b6b5769675b37597a395a375a3b57385739843b562b2815371827152714351862176212180a9409840617575a354a3b193a043a471847153718271a05195415031403176212180a387a187b375b175a17575a38273817380735371437182717031 box27689_11_gram90_run0_eq (box27689_11_gram90_run32_eq)

def box27689_11_gram90 : Tree 12 := .close 54 0x53b995b885a7b59798b695b6b5769675b37597a395a375a3b57385739843b562b2815371827152714351862176212180a9409840617575a354a3b193a043a471847153718271a05195415031403176212180a387a187b375b175a17575a38273817380735371437182717031
private theorem box27689_11_gram90_checked : box27689_11_gram90.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram90_run (by decide +kernel)

def box27689_11_gram88 : Tree 12 := .split 18 0xb193b37575a353714351327061a575a3b57354715371a18775a381739143504343717031 3 7 (107760287403550) box27689_11_gram89 box27689_11_gram90
private theorem box27689_11_gram88_checked : box27689_11_gram88.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram88_run box27689_11_gram88_left_eq box27689_11_gram88_right_eq box27689_11_gram89_checked box27689_11_gram90_checked

private def box27689_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram87_right.bind (run row27689Orientation.signs 4 0x8031817480737031))).map Grid.toRows)
private def box27689_11_gram91_run0 : Option (Grid 12) := box27689_11_gram91_run0Rows.map Grid.ofRows
private theorem box27689_11_gram91_run0_eq : (box27689_11_gram87_right.bind (run row27689Orientation.signs 4 0x8031817480737031)) = box27689_11_gram91_run0 := by decide +kernel

private theorem box27689_11_gram91_run : box27689_11_gram87_right.bind (run row27689Orientation.signs 4 0x8031817480737031) = box27689_11_gram91_run0 :=
  box27689_11_gram91_run0_eq

def box27689_11_gram91 : Tree 12 := .close 4 0x8031817480737031
private theorem box27689_11_gram91_checked : box27689_11_gram91.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram91_run (by decide +kernel)

def box27689_11_gram87 : Tree 12 := .split 1 0xa387 1 7 (-36690539546167) box27689_11_gram88 box27689_11_gram91
private theorem box27689_11_gram87_checked : box27689_11_gram87.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram81_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram87_run box27689_11_gram87_left_eq box27689_11_gram87_right_eq box27689_11_gram88_checked box27689_11_gram91_checked

def box27689_11_gram81 : Tree 12 := .split 2 0x75a1a187 3 7 (96597973334866) box27689_11_gram82 box27689_11_gram87
private theorem box27689_11_gram81_checked : box27689_11_gram81.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram81_run box27689_11_gram81_left_eq box27689_11_gram81_right_eq box27689_11_gram82_checked box27689_11_gram87_checked

def box27689_11_gram67 : Tree 12 := .split 0 0x0 1 7 (-47885108687235) box27689_11_gram68 box27689_11_gram81
theorem box27689_11_gram67_checked : box27689_11_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram67_run box27689_11_gram67_left_eq box27689_11_gram67_right_eq box27689_11_gram68_checked box27689_11_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
