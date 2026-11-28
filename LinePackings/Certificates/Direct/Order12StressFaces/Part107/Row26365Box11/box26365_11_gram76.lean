module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

/-! # Gram checks for row 26365 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram50_right.bind (run row26365Orientation.signs 9 0xa261a186a821a261a1656543639474929642))).map Grid.toRows)
private def box26365_11_gram76_run0 : Option (Grid 12) := box26365_11_gram76_run0Rows.map Grid.ofRows
private theorem box26365_11_gram76_run0_eq : (box26365_11_gram50_right.bind (run row26365Orientation.signs 9 0xa261a186a821a261a1656543639474929642)) = box26365_11_gram76_run0 := by decide +kernel

private theorem box26365_11_gram76_run : box26365_11_gram50_right.bind (run row26365Orientation.signs 9 0xa261a186a821a261a1656543639474929642) = box26365_11_gram76_run0 :=
  box26365_11_gram76_run0_eq

private def box26365_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram76_run0 0 0 2 4 (-123896344051505) false).map Grid.toRows)
private def box26365_11_gram76_left : Option (Grid 12) := box26365_11_gram76_leftRows.map Grid.ofRows
private theorem box26365_11_gram76_left_eq : splitChild? row26365Orientation.signs box26365_11_gram76_run0 0 0 2 4 (-123896344051505) false = box26365_11_gram76_left := by decide +kernel

private def box26365_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram76_run0 0 0 2 4 (-123896344051505) true).map Grid.toRows)
private def box26365_11_gram76_right : Option (Grid 12) := box26365_11_gram76_rightRows.map Grid.ofRows
private theorem box26365_11_gram76_right_eq : splitChild? row26365Orientation.signs box26365_11_gram76_run0 0 0 2 4 (-123896344051505) true = box26365_11_gram76_right := by decide +kernel

private def box26365_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram76_left.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a953a951a821a3215321a386a186a16565a1a251a821a186a16565a1a251a82163409140a16560945293709265a1a25190415321a186639452939642904270429132a82132402140))).map Grid.toRows)
private def box26365_11_gram77_run0 : Option (Grid 12) := box26365_11_gram77_run0Rows.map Grid.ofRows
private theorem box26365_11_gram77_run0_eq : (box26365_11_gram76_left.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a953a951a821a3215321a386a186a16565a1a251a821a186a16565a1a251a82163409140a16560945293709265a1a25190415321a186639452939642904270429132a82132402140)) = box26365_11_gram77_run0 := by decide +kernel

private def box26365_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram77_run0.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a953a951a821a321))).map Grid.toRows)
private def box26365_11_gram77_run32 : Option (Grid 12) := box26365_11_gram77_run32Rows.map Grid.ofRows
private theorem box26365_11_gram77_run32_eq : (box26365_11_gram77_run0.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a953a951a821a321)) = box26365_11_gram77_run32 := by decide +kernel

private def box26365_11_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram77_run32.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293))).map Grid.toRows)
private def box26365_11_gram77_run64 : Option (Grid 12) := box26365_11_gram77_run64Rows.map Grid.ofRows
private theorem box26365_11_gram77_run64_eq : (box26365_11_gram77_run32.bind (run row26365Orientation.signs 32 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293)) = box26365_11_gram77_run64 := by decide +kernel

private def box26365_11_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram77_run64.bind (run row26365Orientation.signs 11 0xa297a386a186a165a95365a1a251a821a321a297a386))).map Grid.toRows)
private def box26365_11_gram77_run96 : Option (Grid 12) := box26365_11_gram77_run96Rows.map Grid.ofRows
private theorem box26365_11_gram77_run96_eq : (box26365_11_gram77_run64.bind (run row26365Orientation.signs 11 0xa297a386a186a165a95365a1a251a821a321a297a386)) = box26365_11_gram77_run96 := by decide +kernel

private theorem box26365_11_gram77_run : box26365_11_gram76_left.bind (run row26365Orientation.signs 107 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a953a951a821a3215321a386a186a16565a1a251a821a186a16565a1a251a82163409140a16560945293709265a1a25190415321a186639452939642904270429132a82132402140) = box26365_11_gram77_run96 :=
  run_from_eq row26365Orientation.signs 32 75 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a953a951a821a3215321a386a186a16565a1a251a821a186a16565a1a251a82163409140a16560945293709265a1a25190415321a186639452939642904270429132a82132402140 box26365_11_gram77_run0_eq (run_from_eq row26365Orientation.signs 32 43 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a953a951a821a321 box26365_11_gram77_run32_eq (run_from_eq row26365Orientation.signs 32 11 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293 box26365_11_gram77_run64_eq (box26365_11_gram77_run96_eq)))

private def box26365_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram77_run96 0 0 2 9 (-128278863689441) false).map Grid.toRows)
private def box26365_11_gram77_left : Option (Grid 12) := box26365_11_gram77_leftRows.map Grid.ofRows
private theorem box26365_11_gram77_left_eq : splitChild? row26365Orientation.signs box26365_11_gram77_run96 0 0 2 9 (-128278863689441) false = box26365_11_gram77_left := by decide +kernel

private def box26365_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram77_run96 0 0 2 9 (-128278863689441) true).map Grid.toRows)
private def box26365_11_gram77_right : Option (Grid 12) := box26365_11_gram77_rightRows.map Grid.ofRows
private theorem box26365_11_gram77_right_eq : splitChild? row26365Orientation.signs box26365_11_gram77_run96 0 0 2 9 (-128278863689441) true = box26365_11_gram77_right := by decide +kernel

private def box26365_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram77_left.bind (run row26365Orientation.signs 32 0x82313290934082a681a6a296a1952194a962a261a951a251934190419140a18691a5a19521945293a962a2519041a82153219140a297a18691a55293a9539072a9629642a251a821a321))).map Grid.toRows)
private def box26365_11_gram78_run0 : Option (Grid 12) := box26365_11_gram78_run0Rows.map Grid.ofRows
private theorem box26365_11_gram78_run0_eq : (box26365_11_gram77_left.bind (run row26365Orientation.signs 32 0x82313290934082a681a6a296a1952194a962a261a951a251934190419140a18691a5a19521945293a962a2519041a82153219140a297a18691a55293a9539072a9629642a251a821a321)) = box26365_11_gram78_run0 := by decide +kernel

private def box26365_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram78_run0.bind (run row26365Orientation.signs 5 0x82313290934082a681a6))).map Grid.toRows)
private def box26365_11_gram78_run32 : Option (Grid 12) := box26365_11_gram78_run32Rows.map Grid.ofRows
private theorem box26365_11_gram78_run32_eq : (box26365_11_gram78_run0.bind (run row26365Orientation.signs 5 0x82313290934082a681a6)) = box26365_11_gram78_run32 := by decide +kernel

private theorem box26365_11_gram78_run : box26365_11_gram77_left.bind (run row26365Orientation.signs 37 0x82313290934082a681a6a296a1952194a962a261a951a251934190419140a18691a5a19521945293a962a2519041a82153219140a297a18691a55293a9539072a9629642a251a821a321) = box26365_11_gram78_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0x82313290934082a681a6a296a1952194a962a261a951a251934190419140a18691a5a19521945293a962a2519041a82153219140a297a18691a55293a9539072a9629642a251a821a321 box26365_11_gram78_run0_eq (box26365_11_gram78_run32_eq)

def box26365_11_gram78 : Tree 12 := .close 37 0x82313290934082a681a6a296a1952194a962a261a951a251934190419140a18691a5a19521945293a962a2519041a82153219140a297a18691a55293a9539072a9629642a251a821a321
private theorem box26365_11_gram78_checked : box26365_11_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram78_run (by decide +kernel)

private def box26365_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram77_right.bind (run row26365Orientation.signs 10 0xa195a962a261a2519140a1955293a96296429042))).map Grid.toRows)
private def box26365_11_gram79_run0 : Option (Grid 12) := box26365_11_gram79_run0Rows.map Grid.ofRows
private theorem box26365_11_gram79_run0_eq : (box26365_11_gram77_right.bind (run row26365Orientation.signs 10 0xa195a962a261a2519140a1955293a96296429042)) = box26365_11_gram79_run0 := by decide +kernel

private theorem box26365_11_gram79_run : box26365_11_gram77_right.bind (run row26365Orientation.signs 10 0xa195a962a261a2519140a1955293a96296429042) = box26365_11_gram79_run0 :=
  box26365_11_gram79_run0_eq

def box26365_11_gram79 : Tree 12 := .close 10 0xa195a962a261a2519140a1955293a96296429042
private theorem box26365_11_gram79_checked : box26365_11_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram79_run (by decide +kernel)

def box26365_11_gram77 : Tree 12 := .split 107 0xa297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a321a297a386a186a953a951a821a3215321a386a186a16565a1a251a821a186a16565a1a251a82163409140a16560945293709265a1a25190415321a186639452939642904270429132a82132402140 2 9 (-128278863689441) box26365_11_gram78 box26365_11_gram79
private theorem box26365_11_gram77_checked : box26365_11_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram77_run box26365_11_gram77_left_eq box26365_11_gram77_right_eq box26365_11_gram78_checked box26365_11_gram79_checked

private def box26365_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram76_right.bind (run row26365Orientation.signs 1 0xa264))).map Grid.toRows)
private def box26365_11_gram80_run0 : Option (Grid 12) := box26365_11_gram80_run0Rows.map Grid.ofRows
private theorem box26365_11_gram80_run0_eq : (box26365_11_gram76_right.bind (run row26365Orientation.signs 1 0xa264)) = box26365_11_gram80_run0 := by decide +kernel

private theorem box26365_11_gram80_run : box26365_11_gram76_right.bind (run row26365Orientation.signs 1 0xa264) = box26365_11_gram80_run0 :=
  box26365_11_gram80_run0_eq

private def box26365_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram80_run0 0 0 2 9 (-128278863689441) false).map Grid.toRows)
private def box26365_11_gram80_left : Option (Grid 12) := box26365_11_gram80_leftRows.map Grid.ofRows
private theorem box26365_11_gram80_left_eq : splitChild? row26365Orientation.signs box26365_11_gram80_run0 0 0 2 9 (-128278863689441) false = box26365_11_gram80_left := by decide +kernel

private def box26365_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram80_run0 0 0 2 9 (-128278863689441) true).map Grid.toRows)
private def box26365_11_gram80_right : Option (Grid 12) := box26365_11_gram80_rightRows.map Grid.ofRows
private theorem box26365_11_gram80_right_eq : splitChild? row26365Orientation.signs box26365_11_gram80_run0 0 0 2 9 (-128278863689441) true = box26365_11_gram80_right := by decide +kernel

private def box26365_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram80_left.bind (run row26365Orientation.signs 32 0xa186a821a297a261a951a186a821a297a261a951a186a821a297a9519140a186907270929072a821a29770962194a951904191409130a186a165659390727062a8216340a297a1656394659376926092a9629642))).map Grid.toRows)
private def box26365_11_gram81_run0 : Option (Grid 12) := box26365_11_gram81_run0Rows.map Grid.ofRows
private theorem box26365_11_gram81_run0_eq : (box26365_11_gram80_left.bind (run row26365Orientation.signs 32 0xa186a821a297a261a951a186a821a297a261a951a186a821a297a9519140a186907270929072a821a29770962194a951904191409130a186a165659390727062a8216340a297a1656394659376926092a9629642)) = box26365_11_gram81_run0 := by decide +kernel

private def box26365_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram81_run0.bind (run row26365Orientation.signs 10 0xa186a821a297a261a951a186a821a297a261a951))).map Grid.toRows)
private def box26365_11_gram81_run32 : Option (Grid 12) := box26365_11_gram81_run32Rows.map Grid.ofRows
private theorem box26365_11_gram81_run32_eq : (box26365_11_gram81_run0.bind (run row26365Orientation.signs 10 0xa186a821a297a261a951a186a821a297a261a951)) = box26365_11_gram81_run32 := by decide +kernel

private theorem box26365_11_gram81_run : box26365_11_gram80_left.bind (run row26365Orientation.signs 42 0xa186a821a297a261a951a186a821a297a261a951a186a821a297a9519140a186907270929072a821a29770962194a951904191409130a186a165659390727062a8216340a297a1656394659376926092a9629642) = box26365_11_gram81_run32 :=
  run_from_eq row26365Orientation.signs 32 10 0xa186a821a297a261a951a186a821a297a261a951a186a821a297a9519140a186907270929072a821a29770962194a951904191409130a186a165659390727062a8216340a297a1656394659376926092a9629642 box26365_11_gram81_run0_eq (box26365_11_gram81_run32_eq)

private def box26365_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram81_run32 0 0 2 4 (-115851546014421) false).map Grid.toRows)
private def box26365_11_gram81_left : Option (Grid 12) := box26365_11_gram81_leftRows.map Grid.ofRows
private theorem box26365_11_gram81_left_eq : splitChild? row26365Orientation.signs box26365_11_gram81_run32 0 0 2 4 (-115851546014421) false = box26365_11_gram81_left := by decide +kernel

private def box26365_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram81_run32 0 0 2 4 (-115851546014421) true).map Grid.toRows)
private def box26365_11_gram81_right : Option (Grid 12) := box26365_11_gram81_rightRows.map Grid.ofRows
private theorem box26365_11_gram81_right_eq : splitChild? row26365Orientation.signs box26365_11_gram81_run32 0 0 2 4 (-115851546014421) true = box26365_11_gram81_right := by decide +kernel

private def box26365_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram81_left.bind (run row26365Orientation.signs 32 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251a821a3215321a297a386a186a1655293a953a96265a1a251a821a3215321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a165639461942194659352938043639296428432a261a951a82132402140))).map Grid.toRows)
private def box26365_11_gram82_run0 : Option (Grid 12) := box26365_11_gram82_run0Rows.map Grid.ofRows
private theorem box26365_11_gram82_run0_eq : (box26365_11_gram81_left.bind (run row26365Orientation.signs 32 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251a821a3215321a297a386a186a1655293a953a96265a1a251a821a3215321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a165639461942194659352938043639296428432a261a951a82132402140)) = box26365_11_gram82_run0 := by decide +kernel

private def box26365_11_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram82_run0.bind (run row26365Orientation.signs 32 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251a821a3215321a297a386a186a1655293a953a96265a1a251a821a3215321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251))).map Grid.toRows)
private def box26365_11_gram82_run32 : Option (Grid 12) := box26365_11_gram82_run32Rows.map Grid.ofRows
private theorem box26365_11_gram82_run32_eq : (box26365_11_gram82_run0.bind (run row26365Orientation.signs 32 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251a821a3215321a297a386a186a1655293a953a96265a1a251a821a3215321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251)) = box26365_11_gram82_run32 := by decide +kernel

private def box26365_11_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram82_run32.bind (run row26365Orientation.signs 32 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251))).map Grid.toRows)
private def box26365_11_gram82_run64 : Option (Grid 12) := box26365_11_gram82_run64Rows.map Grid.ofRows
private theorem box26365_11_gram82_run64_eq : (box26365_11_gram82_run32.bind (run row26365Orientation.signs 32 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251)) = box26365_11_gram82_run64 := by decide +kernel

private def box26365_11_gram82_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram82_run64.bind (run row26365Orientation.signs 6 0x823132402140321081a6a195))).map Grid.toRows)
private def box26365_11_gram82_run96 : Option (Grid 12) := box26365_11_gram82_run96Rows.map Grid.ofRows
private theorem box26365_11_gram82_run96_eq : (box26365_11_gram82_run64.bind (run row26365Orientation.signs 6 0x823132402140321081a6a195)) = box26365_11_gram82_run96 := by decide +kernel

private theorem box26365_11_gram82_run : box26365_11_gram81_left.bind (run row26365Orientation.signs 102 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251a821a3215321a297a386a186a1655293a953a96265a1a251a821a3215321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a165639461942194659352938043639296428432a261a951a82132402140) = box26365_11_gram82_run96 :=
  run_from_eq row26365Orientation.signs 32 70 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251a821a3215321a297a386a186a1655293a953a96265a1a251a821a3215321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a165639461942194659352938043639296428432a261a951a82132402140 box26365_11_gram82_run0_eq (run_from_eq row26365Orientation.signs 32 38 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251a821a3215321a297a386a186a1655293a953a96265a1a251a821a3215321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251 box26365_11_gram82_run32_eq (run_from_eq row26365Orientation.signs 32 6 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251 box26365_11_gram82_run64_eq (box26365_11_gram82_run96_eq)))

def box26365_11_gram82 : Tree 12 := .close 102 0x823132402140321081a6a195619421948143a962a251a82184609140a186619421945293609290429041a821532191a5a1652194a96265a1a251a297a18691a5a1655293a953a96265a1a251a821a3215321a297a386a186a1655293a953a96265a1a251a821a3215321a297a386a186a165a95365a1a251a821a321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a1655293a95365a1a251a821a3215321a297a386a186a165639461942194659352938043639296428432a261a951a82132402140
private theorem box26365_11_gram82_checked : box26365_11_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram82_run (by decide +kernel)

private def box26365_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram81_right.bind (run row26365Orientation.signs 4 0x7240749270929042))).map Grid.toRows)
private def box26365_11_gram83_run0 : Option (Grid 12) := box26365_11_gram83_run0Rows.map Grid.ofRows
private theorem box26365_11_gram83_run0_eq : (box26365_11_gram81_right.bind (run row26365Orientation.signs 4 0x7240749270929042)) = box26365_11_gram83_run0 := by decide +kernel

private theorem box26365_11_gram83_run : box26365_11_gram81_right.bind (run row26365Orientation.signs 4 0x7240749270929042) = box26365_11_gram83_run0 :=
  box26365_11_gram83_run0_eq

def box26365_11_gram83 : Tree 12 := .close 4 0x7240749270929042
private theorem box26365_11_gram83_checked : box26365_11_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram83_run (by decide +kernel)

def box26365_11_gram81 : Tree 12 := .split 42 0xa186a821a297a261a951a186a821a297a261a951a186a821a297a9519140a186907270929072a821a29770962194a951904191409130a186a165659390727062a8216340a297a1656394659376926092a9629642 2 4 (-115851546014421) box26365_11_gram82 box26365_11_gram83
private theorem box26365_11_gram81_checked : box26365_11_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram81_run box26365_11_gram81_left_eq box26365_11_gram81_right_eq box26365_11_gram82_checked box26365_11_gram83_checked

private def box26365_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram80_right.bind (run row26365Orientation.signs 16 0x9140a18670929072a8217096a276a16521946593769274926092964290429132))).map Grid.toRows)
private def box26365_11_gram84_run0 : Option (Grid 12) := box26365_11_gram84_run0Rows.map Grid.ofRows
private theorem box26365_11_gram84_run0_eq : (box26365_11_gram80_right.bind (run row26365Orientation.signs 16 0x9140a18670929072a8217096a276a16521946593769274926092964290429132)) = box26365_11_gram84_run0 := by decide +kernel

private theorem box26365_11_gram84_run : box26365_11_gram80_right.bind (run row26365Orientation.signs 16 0x9140a18670929072a8217096a276a16521946593769274926092964290429132) = box26365_11_gram84_run0 :=
  box26365_11_gram84_run0_eq

private def box26365_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram84_run0 0 0 2 4 (-115851546014421) false).map Grid.toRows)
private def box26365_11_gram84_left : Option (Grid 12) := box26365_11_gram84_leftRows.map Grid.ofRows
private theorem box26365_11_gram84_left_eq : splitChild? row26365Orientation.signs box26365_11_gram84_run0 0 0 2 4 (-115851546014421) false = box26365_11_gram84_left := by decide +kernel

private def box26365_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram84_run0 0 0 2 4 (-115851546014421) true).map Grid.toRows)
private def box26365_11_gram84_right : Option (Grid 12) := box26365_11_gram84_rightRows.map Grid.ofRows
private theorem box26365_11_gram84_right_eq : splitChild? row26365Orientation.signs box26365_11_gram84_run0 0 0 2 4 (-115851546014421) true = box26365_11_gram84_right := by decide +kernel

private def box26365_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram84_left.bind (run row26365Orientation.signs 19 0xa195a962a251a1868143a842846091406140a276529380436092964276429042843232402140))).map Grid.toRows)
private def box26365_11_gram85_run0 : Option (Grid 12) := box26365_11_gram85_run0Rows.map Grid.ofRows
private theorem box26365_11_gram85_run0_eq : (box26365_11_gram84_left.bind (run row26365Orientation.signs 19 0xa195a962a251a1868143a842846091406140a276529380436092964276429042843232402140)) = box26365_11_gram85_run0 := by decide +kernel

private theorem box26365_11_gram85_run : box26365_11_gram84_left.bind (run row26365Orientation.signs 19 0xa195a962a251a1868143a842846091406140a276529380436092964276429042843232402140) = box26365_11_gram85_run0 :=
  box26365_11_gram85_run0_eq

def box26365_11_gram85 : Tree 12 := .close 19 0xa195a962a251a1868143a842846091406140a276529380436092964276429042843232402140
private theorem box26365_11_gram85_checked : box26365_11_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram85_run (by decide +kernel)

private def box26365_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram84_right.bind (run row26365Orientation.signs 32 0xa962a281a861a261a9518231a8219640924032409140614081a6a186a1956194a97474929072a962a842a74296429142904260428432a2613241924021407420))).map Grid.toRows)
private def box26365_11_gram86_run0 : Option (Grid 12) := box26365_11_gram86_run0Rows.map Grid.ofRows
private theorem box26365_11_gram86_run0_eq : (box26365_11_gram84_right.bind (run row26365Orientation.signs 32 0xa962a281a861a261a9518231a8219640924032409140614081a6a186a1956194a97474929072a962a842a74296429142904260428432a2613241924021407420)) = box26365_11_gram86_run0 := by decide +kernel

private theorem box26365_11_gram86_run : box26365_11_gram84_right.bind (run row26365Orientation.signs 32 0xa962a281a861a261a9518231a8219640924032409140614081a6a186a1956194a97474929072a962a842a74296429142904260428432a2613241924021407420) = box26365_11_gram86_run0 :=
  box26365_11_gram86_run0_eq

def box26365_11_gram86 : Tree 12 := .close 32 0xa962a281a861a261a9518231a8219640924032409140614081a6a186a1956194a97474929072a962a842a74296429142904260428432a2613241924021407420
private theorem box26365_11_gram86_checked : box26365_11_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram86_run (by decide +kernel)

def box26365_11_gram84 : Tree 12 := .split 16 0x9140a18670929072a8217096a276a16521946593769274926092964290429132 2 4 (-115851546014421) box26365_11_gram85 box26365_11_gram86
private theorem box26365_11_gram84_checked : box26365_11_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram84_run box26365_11_gram84_left_eq box26365_11_gram84_right_eq box26365_11_gram85_checked box26365_11_gram86_checked

def box26365_11_gram80 : Tree 12 := .split 1 0xa264 2 9 (-128278863689441) box26365_11_gram81 box26365_11_gram84
private theorem box26365_11_gram80_checked : box26365_11_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram80_run box26365_11_gram80_left_eq box26365_11_gram80_right_eq box26365_11_gram81_checked box26365_11_gram84_checked

def box26365_11_gram76 : Tree 12 := .split 9 0xa261a186a821a261a1656543639474929642 2 4 (-123896344051505) box26365_11_gram77 box26365_11_gram80
theorem box26365_11_gram76_checked : box26365_11_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram76_run box26365_11_gram76_left_eq box26365_11_gram76_right_eq box26365_11_gram77_checked box26365_11_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
