module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box04.Bounds

/-! # Gram checks for row 23860 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram0_left.bind (run row23860Orientation.signs 18 0x321073857532502121303210738521537532213032107385215321303210215321303210))).map Grid.toRows)
private def box23860_4_gram1_run0 : Option (Grid 12) := box23860_4_gram1_run0Rows.map Grid.ofRows
private theorem box23860_4_gram1_run0_eq : (box23860_4_gram0_left.bind (run row23860Orientation.signs 18 0x321073857532502121303210738521537532213032107385215321303210215321303210)) = box23860_4_gram1_run0 := by decide +kernel

private theorem box23860_4_gram1_run : box23860_4_gram0_left.bind (run row23860Orientation.signs 18 0x321073857532502121303210738521537532213032107385215321303210215321303210) = box23860_4_gram1_run0 :=
  box23860_4_gram1_run0_eq

private def box23860_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram1_run0 0 0 1 11 (62993015669375) false).map Grid.toRows)
private def box23860_4_gram1_left : Option (Grid 12) := box23860_4_gram1_leftRows.map Grid.ofRows
private theorem box23860_4_gram1_left_eq : splitChild? row23860Orientation.signs box23860_4_gram1_run0 0 0 1 11 (62993015669375) false = box23860_4_gram1_left := by decide +kernel

private def box23860_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram1_run0 0 0 1 11 (62993015669375) true).map Grid.toRows)
private def box23860_4_gram1_right : Option (Grid 12) := box23860_4_gram1_rightRows.map Grid.ofRows
private theorem box23860_4_gram1_right_eq : splitChild? row23860Orientation.signs box23860_4_gram1_run0 0 0 1 11 (62993015669375) true = box23860_4_gram1_right := by decide +kernel

private def box23860_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram1_left.bind (run row23860Orientation.signs 32 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460324021307385b15461939863425321539243914363426042753286b154b1b051405143215021324021307385b15461934253215391436342753254b1405143215021324021307385b15442532153753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251))).map Grid.toRows)
private def box23860_4_gram2_run0 : Option (Grid 12) := box23860_4_gram2_run0Rows.map Grid.ofRows
private theorem box23860_4_gram2_run0_eq : (box23860_4_gram1_left.bind (run row23860Orientation.signs 32 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460324021307385b15461939863425321539243914363426042753286b154b1b051405143215021324021307385b15461934253215391436342753254b1405143215021324021307385b15442532153753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251)) = box23860_4_gram2_run0 := by decide +kernel

private def box23860_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram2_run0.bind (run row23860Orientation.signs 32 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460324021307385b15461939863425321539243914363426042753286b154b1b051405143215021324021307385b15461934253215391436342753254b140514321))).map Grid.toRows)
private def box23860_4_gram2_run32 : Option (Grid 12) := box23860_4_gram2_run32Rows.map Grid.ofRows
private theorem box23860_4_gram2_run32_eq : (box23860_4_gram2_run0.bind (run row23860Orientation.signs 32 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460324021307385b15461939863425321539243914363426042753286b154b1b051405143215021324021307385b15461934253215391436342753254b140514321)) = box23860_4_gram2_run32 := by decide +kernel

private def box23860_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram2_run32.bind (run row23860Orientation.signs 32 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460))).map Grid.toRows)
private def box23860_4_gram2_run64 : Option (Grid 12) := box23860_4_gram2_run64Rows.map Grid.ofRows
private theorem box23860_4_gram2_run64_eq : (box23860_4_gram2_run32.bind (run row23860Orientation.signs 32 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460)) = box23860_4_gram2_run64 := by decide +kernel

private def box23860_4_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram2_run64.bind (run row23860Orientation.signs 32 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b19581405143215021))).map Grid.toRows)
private def box23860_4_gram2_run96 : Option (Grid 12) := box23860_4_gram2_run96Rows.map Grid.ofRows
private theorem box23860_4_gram2_run96_eq : (box23860_4_gram2_run64.bind (run row23860Orientation.signs 32 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b19581405143215021)) = box23860_4_gram2_run96 := by decide +kernel

private def box23860_4_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram2_run96.bind (run row23860Orientation.signs 4 0x5397958797857385))).map Grid.toRows)
private def box23860_4_gram2_run128 : Option (Grid 12) := box23860_4_gram2_run128Rows.map Grid.ofRows
private theorem box23860_4_gram2_run128_eq : (box23860_4_gram2_run96.bind (run row23860Orientation.signs 4 0x5397958797857385)) = box23860_4_gram2_run128 := by decide +kernel

private theorem box23860_4_gram2_run : box23860_4_gram1_left.bind (run row23860Orientation.signs 132 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460324021307385b15461939863425321539243914363426042753286b154b1b051405143215021324021307385b15461934253215391436342753254b1405143215021324021307385b15442532153753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251) = box23860_4_gram2_run128 :=
  run_from_eq row23860Orientation.signs 32 100 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460324021307385b15461939863425321539243914363426042753286b154b1b051405143215021324021307385b15461934253215391436342753254b1405143215021324021307385b15442532153753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251 box23860_4_gram2_run0_eq (run_from_eq row23860Orientation.signs 32 68 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460324021307385b15461939863425321539243914363426042753286b154b1b051405143215021324021307385b15461934253215391436342753254b140514321 box23860_4_gram2_run32_eq (run_from_eq row23860Orientation.signs 32 36 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460 box23860_4_gram2_run64_eq (run_from_eq row23860Orientation.signs 32 4 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b19581405143215021 box23860_4_gram2_run96_eq (box23860_4_gram2_run128_eq))))

def box23860_4_gram2 : Tree 12 := .close 132 0x539795879785738597a47532743298b195814321b960986094603240213074a991b8b09894a78096738597a49863975342539543634260427532743286b154b195814051432150218690b96094603240213091b894a78096738597a4b1546193986397534253215395436342604295327532743286b154b1b05140519231432150218690b9609460324021307385b15461939863425321539243914363426042753286b154b1b051405143215021324021307385b15461934253215391436342753254b1405143215021324021307385b15442532153753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251
private theorem box23860_4_gram2_checked : box23860_4_gram2.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram2_run (by decide +kernel)

private def box23860_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
private def box23860_4_gram3_run0 : Option (Grid 12) := box23860_4_gram3_run0Rows.map Grid.ofRows
private theorem box23860_4_gram3_run0_eq : (box23860_4_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_4_gram3_run0 := by decide +kernel

private theorem box23860_4_gram3_run : box23860_4_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_4_gram3_run0 :=
  box23860_4_gram3_run0_eq

private def box23860_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram3_run0 0 0 0 5 (163359266321962) false).map Grid.toRows)
private def box23860_4_gram3_left : Option (Grid 12) := box23860_4_gram3_leftRows.map Grid.ofRows
private theorem box23860_4_gram3_left_eq : splitChild? row23860Orientation.signs box23860_4_gram3_run0 0 0 0 5 (163359266321962) false = box23860_4_gram3_left := by decide +kernel

private def box23860_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram3_run0 0 0 0 5 (163359266321962) true).map Grid.toRows)
private def box23860_4_gram3_right : Option (Grid 12) := box23860_4_gram3_rightRows.map Grid.ofRows
private theorem box23860_4_gram3_right_eq : splitChild? row23860Orientation.signs box23860_4_gram3_run0 0 0 0 5 (163359266321962) true = box23860_4_gram3_right := by decide +kernel

private def box23860_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram3_left.bind (run row23860Orientation.signs 32 0x94a797a4975395327532743292319560946053104210321074a9738597a497537453956260529532753292314321502164b0946092604260916021506540614021305310321061b5738560527532b05140515021215065405310))).map Grid.toRows)
private def box23860_4_gram4_run0 : Option (Grid 12) := box23860_4_gram4_run0Rows.map Grid.ofRows
private theorem box23860_4_gram4_run0_eq : (box23860_4_gram3_left.bind (run row23860Orientation.signs 32 0x94a797a4975395327532743292319560946053104210321074a9738597a497537453956260529532753292314321502164b0946092604260916021506540614021305310321061b5738560527532b05140515021215065405310)) = box23860_4_gram4_run0 := by decide +kernel

private def box23860_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram4_run0.bind (run row23860Orientation.signs 13 0x94a797a4975395327532743292319560946053104210321074a9))).map Grid.toRows)
private def box23860_4_gram4_run32 : Option (Grid 12) := box23860_4_gram4_run32Rows.map Grid.ofRows
private theorem box23860_4_gram4_run32_eq : (box23860_4_gram4_run0.bind (run row23860Orientation.signs 13 0x94a797a4975395327532743292319560946053104210321074a9)) = box23860_4_gram4_run32 := by decide +kernel

private theorem box23860_4_gram4_run : box23860_4_gram3_left.bind (run row23860Orientation.signs 45 0x94a797a4975395327532743292319560946053104210321074a9738597a497537453956260529532753292314321502164b0946092604260916021506540614021305310321061b5738560527532b05140515021215065405310) = box23860_4_gram4_run32 :=
  run_from_eq row23860Orientation.signs 32 13 0x94a797a4975395327532743292319560946053104210321074a9738597a497537453956260529532753292314321502164b0946092604260916021506540614021305310321061b5738560527532b05140515021215065405310 box23860_4_gram4_run0_eq (box23860_4_gram4_run32_eq)

def box23860_4_gram4 : Tree 12 := .close 45 0x94a797a4975395327532743292319560946053104210321074a9738597a497537453956260529532753292314321502164b0946092604260916021506540614021305310321061b5738560527532b05140515021215065405310
private theorem box23860_4_gram4_checked : box23860_4_gram4.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram4_run (by decide +kernel)

private def box23860_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram3_right.bind (run row23860Orientation.signs 4 0x4251213032102153))).map Grid.toRows)
private def box23860_4_gram5_run0 : Option (Grid 12) := box23860_4_gram5_run0Rows.map Grid.ofRows
private theorem box23860_4_gram5_run0_eq : (box23860_4_gram3_right.bind (run row23860Orientation.signs 4 0x4251213032102153)) = box23860_4_gram5_run0 := by decide +kernel

private theorem box23860_4_gram5_run : box23860_4_gram3_right.bind (run row23860Orientation.signs 4 0x4251213032102153) = box23860_4_gram5_run0 :=
  box23860_4_gram5_run0_eq

private def box23860_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram5_run0 0 0 1 11 (86612758542120) false).map Grid.toRows)
private def box23860_4_gram5_left : Option (Grid 12) := box23860_4_gram5_leftRows.map Grid.ofRows
private theorem box23860_4_gram5_left_eq : splitChild? row23860Orientation.signs box23860_4_gram5_run0 0 0 1 11 (86612758542120) false = box23860_4_gram5_left := by decide +kernel

private def box23860_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram5_run0 0 0 1 11 (86612758542120) true).map Grid.toRows)
private def box23860_4_gram5_right : Option (Grid 12) := box23860_4_gram5_rightRows.map Grid.ofRows
private theorem box23860_4_gram5_right_eq : splitChild? row23860Orientation.signs box23860_4_gram5_run0 0 0 1 11 (86612758542120) true = box23860_4_gram5_right := by decide +kernel

private def box23860_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram5_left.bind (run row23860Orientation.signs 5 0x4321b310425354b1b051))).map Grid.toRows)
private def box23860_4_gram6_run0 : Option (Grid 12) := box23860_4_gram6_run0Rows.map Grid.ofRows
private theorem box23860_4_gram6_run0_eq : (box23860_4_gram5_left.bind (run row23860Orientation.signs 5 0x4321b310425354b1b051)) = box23860_4_gram6_run0 := by decide +kernel

private theorem box23860_4_gram6_run : box23860_4_gram5_left.bind (run row23860Orientation.signs 5 0x4321b310425354b1b051) = box23860_4_gram6_run0 :=
  box23860_4_gram6_run0_eq

private def box23860_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram6_run0 0 0 0 5 (184035369613903) false).map Grid.toRows)
private def box23860_4_gram6_left : Option (Grid 12) := box23860_4_gram6_leftRows.map Grid.ofRows
private theorem box23860_4_gram6_left_eq : splitChild? row23860Orientation.signs box23860_4_gram6_run0 0 0 0 5 (184035369613903) false = box23860_4_gram6_left := by decide +kernel

private def box23860_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram6_run0 0 0 0 5 (184035369613903) true).map Grid.toRows)
private def box23860_4_gram6_right : Option (Grid 12) := box23860_4_gram6_rightRows.map Grid.ofRows
private theorem box23860_4_gram6_right_eq : splitChild? row23860Orientation.signs box23860_4_gram6_run0 0 0 0 5 (184035369613903) true = box23860_4_gram6_right := by decide +kernel

private def box23860_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram6_left.bind (run row23860Orientation.signs 16 0x7385215360527532946065402130738560527532654032104051215095305310))).map Grid.toRows)
private def box23860_4_gram7_run0 : Option (Grid 12) := box23860_4_gram7_run0Rows.map Grid.ofRows
private theorem box23860_4_gram7_run0_eq : (box23860_4_gram6_left.bind (run row23860Orientation.signs 16 0x7385215360527532946065402130738560527532654032104051215095305310)) = box23860_4_gram7_run0 := by decide +kernel

private theorem box23860_4_gram7_run : box23860_4_gram6_left.bind (run row23860Orientation.signs 16 0x7385215360527532946065402130738560527532654032104051215095305310) = box23860_4_gram7_run0 :=
  box23860_4_gram7_run0_eq

private def box23860_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram7_run0 0 0 1 11 (74802887105747) false).map Grid.toRows)
private def box23860_4_gram7_left : Option (Grid 12) := box23860_4_gram7_leftRows.map Grid.ofRows
private theorem box23860_4_gram7_left_eq : splitChild? row23860Orientation.signs box23860_4_gram7_run0 0 0 1 11 (74802887105747) false = box23860_4_gram7_left := by decide +kernel

private def box23860_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram7_run0 0 0 1 11 (74802887105747) true).map Grid.toRows)
private def box23860_4_gram7_right : Option (Grid 12) := box23860_4_gram7_rightRows.map Grid.ofRows
private theorem box23860_4_gram7_right_eq : splitChild? row23860Orientation.signs box23860_4_gram7_run0 0 0 1 11 (74802887105747) true = box23860_4_gram7_right := by decide +kernel

private def box23860_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram7_left.bind (run row23860Orientation.signs 26 0x94a797a4975395437532743294603240431074a994a7738597a4975374534253753243514051954191b0b9607385753254b1b051))).map Grid.toRows)
private def box23860_4_gram8_run0 : Option (Grid 12) := box23860_4_gram8_run0Rows.map Grid.ofRows
private theorem box23860_4_gram8_run0_eq : (box23860_4_gram7_left.bind (run row23860Orientation.signs 26 0x94a797a4975395437532743294603240431074a994a7738597a4975374534253753243514051954191b0b9607385753254b1b051)) = box23860_4_gram8_run0 := by decide +kernel

private theorem box23860_4_gram8_run : box23860_4_gram7_left.bind (run row23860Orientation.signs 26 0x94a797a4975395437532743294603240431074a994a7738597a4975374534253753243514051954191b0b9607385753254b1b051) = box23860_4_gram8_run0 :=
  box23860_4_gram8_run0_eq

def box23860_4_gram8 : Tree 12 := .close 26 0x94a797a4975395437532743294603240431074a994a7738597a4975374534253753243514051954191b0b9607385753254b1b051
private theorem box23860_4_gram8_checked : box23860_4_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram8_run (by decide +kernel)

private def box23860_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram7_right.bind (run row23860Orientation.signs 30 0x74a994a797a497537453753294603240431074a994a795b6738597a49753745342536052753243514051954191b0b96065407385753254b1b0513210))).map Grid.toRows)
private def box23860_4_gram9_run0 : Option (Grid 12) := box23860_4_gram9_run0Rows.map Grid.ofRows
private theorem box23860_4_gram9_run0_eq : (box23860_4_gram7_right.bind (run row23860Orientation.signs 30 0x74a994a797a497537453753294603240431074a994a795b6738597a49753745342536052753243514051954191b0b96065407385753254b1b0513210)) = box23860_4_gram9_run0 := by decide +kernel

private theorem box23860_4_gram9_run : box23860_4_gram7_right.bind (run row23860Orientation.signs 30 0x74a994a797a497537453753294603240431074a994a795b6738597a49753745342536052753243514051954191b0b96065407385753254b1b0513210) = box23860_4_gram9_run0 :=
  box23860_4_gram9_run0_eq

def box23860_4_gram9 : Tree 12 := .close 30 0x74a994a797a497537453753294603240431074a994a795b6738597a49753745342536052753243514051954191b0b96065407385753254b1b0513210
private theorem box23860_4_gram9_checked : box23860_4_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box23860_4_gram9_run (by decide +kernel)

def box23860_4_gram7 : Tree 12 := .split 16 0x7385215360527532946065402130738560527532654032104051215095305310 1 11 (74802887105747) box23860_4_gram8 box23860_4_gram9
private theorem box23860_4_gram7_checked : box23860_4_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_4_gram7_run box23860_4_gram7_left_eq box23860_4_gram7_right_eq box23860_4_gram8_checked box23860_4_gram9_checked

private def box23860_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram6_right.bind (run row23860Orientation.signs 15 0x321073852153753232107385215375323210215343514051215095305310))).map Grid.toRows)
private def box23860_4_gram10_run0 : Option (Grid 12) := box23860_4_gram10_run0Rows.map Grid.ofRows
private theorem box23860_4_gram10_run0_eq : (box23860_4_gram6_right.bind (run row23860Orientation.signs 15 0x321073852153753232107385215375323210215343514051215095305310)) = box23860_4_gram10_run0 := by decide +kernel

private theorem box23860_4_gram10_run : box23860_4_gram6_right.bind (run row23860Orientation.signs 15 0x321073852153753232107385215375323210215343514051215095305310) = box23860_4_gram10_run0 :=
  box23860_4_gram10_run0_eq

private def box23860_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram10_run0 0 0 1 11 (74802887105747) false).map Grid.toRows)
private def box23860_4_gram10_left : Option (Grid 12) := box23860_4_gram10_leftRows.map Grid.ofRows
private theorem box23860_4_gram10_left_eq : splitChild? row23860Orientation.signs box23860_4_gram10_run0 0 0 1 11 (74802887105747) false = box23860_4_gram10_left := by decide +kernel

private def box23860_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram10_run0 0 0 1 11 (74802887105747) true).map Grid.toRows)
private def box23860_4_gram10_right : Option (Grid 12) := box23860_4_gram10_rightRows.map Grid.ofRows
private theorem box23860_4_gram10_right_eq : splitChild? row23860Orientation.signs box23860_4_gram10_run0 0 0 1 11 (74802887105747) true = box23860_4_gram10_right := by decide +kernel

private def box23860_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram10_left.bind (run row23860Orientation.signs 32 0x94a79785987597a495437532743298b194b0324074a994a7738597a498b39753425395437532743243514051953194b091b0b960324073854253753254b1b351b051))).map Grid.toRows)
private def box23860_4_gram11_run0 : Option (Grid 12) := box23860_4_gram11_run0Rows.map Grid.ofRows
private theorem box23860_4_gram11_run0_eq : (box23860_4_gram10_left.bind (run row23860Orientation.signs 32 0x94a79785987597a495437532743298b194b0324074a994a7738597a498b39753425395437532743243514051953194b091b0b960324073854253753254b1b351b051)) = box23860_4_gram11_run0 := by decide +kernel

private def box23860_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram11_run0.bind (run row23860Orientation.signs 1 0x94a7))).map Grid.toRows)
private def box23860_4_gram11_run32 : Option (Grid 12) := box23860_4_gram11_run32Rows.map Grid.ofRows
private theorem box23860_4_gram11_run32_eq : (box23860_4_gram11_run0.bind (run row23860Orientation.signs 1 0x94a7)) = box23860_4_gram11_run32 := by decide +kernel

private theorem box23860_4_gram11_run : box23860_4_gram10_left.bind (run row23860Orientation.signs 33 0x94a79785987597a495437532743298b194b0324074a994a7738597a498b39753425395437532743243514051953194b091b0b960324073854253753254b1b351b051) = box23860_4_gram11_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x94a79785987597a495437532743298b194b0324074a994a7738597a498b39753425395437532743243514051953194b091b0b960324073854253753254b1b351b051 box23860_4_gram11_run0_eq (box23860_4_gram11_run32_eq)

def box23860_4_gram11 : Tree 12 := .close 33 0x94a79785987597a495437532743298b194b0324074a994a7738597a498b39753425395437532743243514051953194b091b0b960324073854253753254b1b351b051
private theorem box23860_4_gram11_checked : box23860_4_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram11_run (by decide +kernel)

private def box23860_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram10_right.bind (run row23860Orientation.signs 32 0x74a994a797a49753743274a994a7738597a49753425375327432954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051))).map Grid.toRows)
private def box23860_4_gram12_run0 : Option (Grid 12) := box23860_4_gram12_run0Rows.map Grid.ofRows
private theorem box23860_4_gram12_run0_eq : (box23860_4_gram10_right.bind (run row23860Orientation.signs 32 0x74a994a797a49753743274a994a7738597a49753425375327432954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051)) = box23860_4_gram12_run0 := by decide +kernel

private def box23860_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram12_run0.bind (run row23860Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box23860_4_gram12_run32 : Option (Grid 12) := box23860_4_gram12_run32Rows.map Grid.ofRows
private theorem box23860_4_gram12_run32_eq : (box23860_4_gram12_run0.bind (run row23860Orientation.signs 1 0x74a9)) = box23860_4_gram12_run32 := by decide +kernel

private theorem box23860_4_gram12_run : box23860_4_gram10_right.bind (run row23860Orientation.signs 33 0x74a994a797a49753743274a994a7738597a49753425375327432954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051) = box23860_4_gram12_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x74a994a797a49753743274a994a7738597a49753425375327432954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051 box23860_4_gram12_run0_eq (box23860_4_gram12_run32_eq)

def box23860_4_gram12 : Tree 12 := .close 33 0x74a994a797a49753743274a994a7738597a49753425375327432954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051
private theorem box23860_4_gram12_checked : box23860_4_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_4_gram12_run (by decide +kernel)

def box23860_4_gram10 : Tree 12 := .split 15 0x321073852153753232107385215375323210215343514051215095305310 1 11 (74802887105747) box23860_4_gram11 box23860_4_gram12
private theorem box23860_4_gram10_checked : box23860_4_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram10_run box23860_4_gram10_left_eq box23860_4_gram10_right_eq box23860_4_gram11_checked box23860_4_gram12_checked

def box23860_4_gram6 : Tree 12 := .split 5 0x4321b310425354b1b051 0 5 (184035369613903) box23860_4_gram7 box23860_4_gram10
private theorem box23860_4_gram6_checked : box23860_4_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_4_gram6_run box23860_4_gram6_left_eq box23860_4_gram6_right_eq box23860_4_gram7_checked box23860_4_gram10_checked

private def box23860_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram5_right.bind (run row23860Orientation.signs 8 0x7385753284b1845140517385753254b1))).map Grid.toRows)
private def box23860_4_gram13_run0 : Option (Grid 12) := box23860_4_gram13_run0Rows.map Grid.ofRows
private theorem box23860_4_gram13_run0_eq : (box23860_4_gram5_right.bind (run row23860Orientation.signs 8 0x7385753284b1845140517385753254b1)) = box23860_4_gram13_run0 := by decide +kernel

private theorem box23860_4_gram13_run : box23860_4_gram5_right.bind (run row23860Orientation.signs 8 0x7385753284b1845140517385753254b1) = box23860_4_gram13_run0 :=
  box23860_4_gram13_run0_eq

private def box23860_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram13_run0 0 0 0 5 (184035369613903) false).map Grid.toRows)
private def box23860_4_gram13_left : Option (Grid 12) := box23860_4_gram13_leftRows.map Grid.ofRows
private theorem box23860_4_gram13_left_eq : splitChild? row23860Orientation.signs box23860_4_gram13_run0 0 0 0 5 (184035369613903) false = box23860_4_gram13_left := by decide +kernel

private def box23860_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram13_run0 0 0 0 5 (184035369613903) true).map Grid.toRows)
private def box23860_4_gram13_right : Option (Grid 12) := box23860_4_gram13_rightRows.map Grid.ofRows
private theorem box23860_4_gram13_right_eq : splitChild? row23860Orientation.signs box23860_4_gram13_run0 0 0 0 5 (184035369613903) true = box23860_4_gram13_right := by decide +kernel

private def box23860_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram13_left.bind (run row23860Orientation.signs 32 0x74a974b894a7b79597a495739753954074a994a797a4975374537532954074a994a7738597a4975374539562753292312130321074a994a7738597a49753745321539562753292312130321074a9738597a497537453215395627532923121303210738521537532946091602130321073852153753264b061b0b960843021304310321061b573852153605275324351b0514051654095305310))).map Grid.toRows)
private def box23860_4_gram14_run0 : Option (Grid 12) := box23860_4_gram14_run0Rows.map Grid.ofRows
private theorem box23860_4_gram14_run0_eq : (box23860_4_gram13_left.bind (run row23860Orientation.signs 32 0x74a974b894a7b79597a495739753954074a994a797a4975374537532954074a994a7738597a4975374539562753292312130321074a994a7738597a49753745321539562753292312130321074a9738597a497537453215395627532923121303210738521537532946091602130321073852153753264b061b0b960843021304310321061b573852153605275324351b0514051654095305310)) = box23860_4_gram14_run0 := by decide +kernel

private def box23860_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram14_run0.bind (run row23860Orientation.signs 32 0x74a974b894a7b79597a495739753954074a994a797a4975374537532954074a994a7738597a4975374539562753292312130321074a994a7738597a49753745321539562753292312130321074a9738597a49753745321539562))).map Grid.toRows)
private def box23860_4_gram14_run32 : Option (Grid 12) := box23860_4_gram14_run32Rows.map Grid.ofRows
private theorem box23860_4_gram14_run32_eq : (box23860_4_gram14_run0.bind (run row23860Orientation.signs 32 0x74a974b894a7b79597a495739753954074a994a797a4975374537532954074a994a7738597a4975374539562753292312130321074a994a7738597a49753745321539562753292312130321074a9738597a49753745321539562)) = box23860_4_gram14_run32 := by decide +kernel

private def box23860_4_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram14_run32.bind (run row23860Orientation.signs 13 0x74a974b894a7b79597a495739753954074a994a797a497537453))).map Grid.toRows)
private def box23860_4_gram14_run64 : Option (Grid 12) := box23860_4_gram14_run64Rows.map Grid.ofRows
private theorem box23860_4_gram14_run64_eq : (box23860_4_gram14_run32.bind (run row23860Orientation.signs 13 0x74a974b894a7b79597a495739753954074a994a797a497537453)) = box23860_4_gram14_run64 := by decide +kernel

private theorem box23860_4_gram14_run : box23860_4_gram13_left.bind (run row23860Orientation.signs 77 0x74a974b894a7b79597a495739753954074a994a797a4975374537532954074a994a7738597a4975374539562753292312130321074a994a7738597a49753745321539562753292312130321074a9738597a497537453215395627532923121303210738521537532946091602130321073852153753264b061b0b960843021304310321061b573852153605275324351b0514051654095305310) = box23860_4_gram14_run64 :=
  run_from_eq row23860Orientation.signs 32 45 0x74a974b894a7b79597a495739753954074a994a797a4975374537532954074a994a7738597a4975374539562753292312130321074a994a7738597a49753745321539562753292312130321074a9738597a497537453215395627532923121303210738521537532946091602130321073852153753264b061b0b960843021304310321061b573852153605275324351b0514051654095305310 box23860_4_gram14_run0_eq (run_from_eq row23860Orientation.signs 32 13 0x74a974b894a7b79597a495739753954074a994a797a4975374537532954074a994a7738597a4975374539562753292312130321074a994a7738597a49753745321539562753292312130321074a9738597a49753745321539562 box23860_4_gram14_run32_eq (box23860_4_gram14_run64_eq))

def box23860_4_gram14 : Tree 12 := .close 77 0x74a974b894a7b79597a495739753954074a994a797a4975374537532954074a994a7738597a4975374539562753292312130321074a994a7738597a49753745321539562753292312130321074a9738597a497537453215395627532923121303210738521537532946091602130321073852153753264b061b0b960843021304310321061b573852153605275324351b0514051654095305310
private theorem box23860_4_gram14_checked : box23860_4_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram14_run (by decide +kernel)

private def box23860_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram13_right.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532321073852153753232102153321073852153753232102153215095305310))).map Grid.toRows)
private def box23860_4_gram15_run0 : Option (Grid 12) := box23860_4_gram15_run0Rows.map Grid.ofRows
private theorem box23860_4_gram15_run0_eq : (box23860_4_gram13_right.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532321073852153753232102153321073852153753232102153215095305310)) = box23860_4_gram15_run0 := by decide +kernel

private theorem box23860_4_gram15_run : box23860_4_gram13_right.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532321073852153753232102153321073852153753232102153215095305310) = box23860_4_gram15_run0 :=
  box23860_4_gram15_run0_eq

private def box23860_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram15_run0 0 0 1 11 (98422629978492) false).map Grid.toRows)
private def box23860_4_gram15_left : Option (Grid 12) := box23860_4_gram15_leftRows.map Grid.ofRows
private theorem box23860_4_gram15_left_eq : splitChild? row23860Orientation.signs box23860_4_gram15_run0 0 0 1 11 (98422629978492) false = box23860_4_gram15_left := by decide +kernel

private def box23860_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram15_run0 0 0 1 11 (98422629978492) true).map Grid.toRows)
private def box23860_4_gram15_right : Option (Grid 12) := box23860_4_gram15_rightRows.map Grid.ofRows
private theorem box23860_4_gram15_right_eq : splitChild? row23860Orientation.signs box23860_4_gram15_run0 0 0 1 11 (98422629978492) true = box23860_4_gram15_right := by decide +kernel

private def box23860_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram15_left.bind (run row23860Orientation.signs 32 0x4273425343727342324074a994a7738597a49753745342537532954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051))).map Grid.toRows)
private def box23860_4_gram16_run0 : Option (Grid 12) := box23860_4_gram16_run0Rows.map Grid.ofRows
private theorem box23860_4_gram16_run0_eq : (box23860_4_gram15_left.bind (run row23860Orientation.signs 32 0x4273425343727342324074a994a7738597a49753745342537532954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051)) = box23860_4_gram16_run0 := by decide +kernel

private def box23860_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram16_run0.bind (run row23860Orientation.signs 1 0x4273))).map Grid.toRows)
private def box23860_4_gram16_run32 : Option (Grid 12) := box23860_4_gram16_run32Rows.map Grid.ofRows
private theorem box23860_4_gram16_run32_eq : (box23860_4_gram16_run0.bind (run row23860Orientation.signs 1 0x4273)) = box23860_4_gram16_run32 := by decide +kernel

private theorem box23860_4_gram16_run : box23860_4_gram15_left.bind (run row23860Orientation.signs 33 0x4273425343727342324074a994a7738597a49753745342537532954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051) = box23860_4_gram16_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x4273425343727342324074a994a7738597a49753745342537532954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051 box23860_4_gram16_run0_eq (box23860_4_gram16_run32_eq)

def box23860_4_gram16 : Tree 12 := .close 33 0x4273425343727342324074a994a7738597a49753745342537532954194b0324074a994a797a4975374534253435140519541953194b091b0b9607385753254b1b051
private theorem box23860_4_gram16_checked : box23860_4_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram16_run (by decide +kernel)

private def box23860_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram15_right.bind (run row23860Orientation.signs 26 0x43a9a375a54343a9a375a394a54394a7a5b497a4a394ba84a87497537453954194b0843080b44351405191b0b96084b154b1b051))).map Grid.toRows)
private def box23860_4_gram17_run0 : Option (Grid 12) := box23860_4_gram17_run0Rows.map Grid.ofRows
private theorem box23860_4_gram17_run0_eq : (box23860_4_gram15_right.bind (run row23860Orientation.signs 26 0x43a9a375a54343a9a375a394a54394a7a5b497a4a394ba84a87497537453954194b0843080b44351405191b0b96084b154b1b051)) = box23860_4_gram17_run0 := by decide +kernel

private theorem box23860_4_gram17_run : box23860_4_gram15_right.bind (run row23860Orientation.signs 26 0x43a9a375a54343a9a375a394a54394a7a5b497a4a394ba84a87497537453954194b0843080b44351405191b0b96084b154b1b051) = box23860_4_gram17_run0 :=
  box23860_4_gram17_run0_eq

def box23860_4_gram17 : Tree 12 := .close 26 0x43a9a375a54343a9a375a394a54394a7a5b497a4a394ba84a87497537453954194b0843080b44351405191b0b96084b154b1b051
private theorem box23860_4_gram17_checked : box23860_4_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box23860_4_gram17_run (by decide +kernel)

def box23860_4_gram15 : Tree 12 := .split 23 0x73857532738575327385753273857532321073852153753232102153321073852153753232102153215095305310 1 11 (98422629978492) box23860_4_gram16 box23860_4_gram17
private theorem box23860_4_gram15_checked : box23860_4_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram15_run box23860_4_gram15_left_eq box23860_4_gram15_right_eq box23860_4_gram16_checked box23860_4_gram17_checked

def box23860_4_gram13 : Tree 12 := .split 8 0x7385753284b1845140517385753254b1 0 5 (184035369613903) box23860_4_gram14 box23860_4_gram15
private theorem box23860_4_gram13_checked : box23860_4_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram13_run box23860_4_gram13_left_eq box23860_4_gram13_right_eq box23860_4_gram14_checked box23860_4_gram15_checked

def box23860_4_gram5 : Tree 12 := .split 4 0x4251213032102153 1 11 (86612758542120) box23860_4_gram6 box23860_4_gram13
private theorem box23860_4_gram5_checked : box23860_4_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram5_run box23860_4_gram5_left_eq box23860_4_gram5_right_eq box23860_4_gram6_checked box23860_4_gram13_checked

def box23860_4_gram3 : Tree 12 := .split 3 0x4381845154b1 0 5 (163359266321962) box23860_4_gram4 box23860_4_gram5
private theorem box23860_4_gram3_checked : box23860_4_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram3_run box23860_4_gram3_left_eq box23860_4_gram3_right_eq box23860_4_gram4_checked box23860_4_gram5_checked

def box23860_4_gram1 : Tree 12 := .split 18 0x321073857532502121303210738521537532213032107385215321303210215321303210 1 11 (62993015669375) box23860_4_gram2 box23860_4_gram3
theorem box23860_4_gram1_checked : box23860_4_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_4_gram1_run box23860_4_gram1_left_eq box23860_4_gram1_right_eq box23860_4_gram2_checked box23860_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
