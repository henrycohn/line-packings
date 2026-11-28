module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30499_4_start : Option (Grid 12) := box30499_4_startRows.map Grid.ofRows
private theorem box30499_4_start_eq : (some (angleStart row30499Pattern row30499Cuts (206743370393976, 207112806300908))) = box30499_4_start := by decide +kernel

private def box30499_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_4_start.bind (run row30499Orientation.signs 21 0xa382a372326032a7a3826072326070a2a07295b765b742a7b497a38770a6328687a286a2a0828762a062))).map Grid.toRows)
private def box30499_4_gram0_run0 : Option (Grid 12) := box30499_4_gram0_run0Rows.map Grid.ofRows
private theorem box30499_4_gram0_run0_eq : (box30499_4_start.bind (run row30499Orientation.signs 21 0xa382a372326032a7a3826072326070a2a07295b765b742a7b497a38770a6328687a286a2a0828762a062)) = box30499_4_gram0_run0 := by decide +kernel

private theorem box30499_4_gram0_run : box30499_4_start.bind (run row30499Orientation.signs 21 0xa382a372326032a7a3826072326070a2a07295b765b742a7b497a38770a6328687a286a2a0828762a062) = box30499_4_gram0_run0 :=
  box30499_4_gram0_run0_eq

private def box30499_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_4_gram0_run0 0 0 5 10 (81179042792723) false).map Grid.toRows)
private def box30499_4_gram0_left : Option (Grid 12) := box30499_4_gram0_leftRows.map Grid.ofRows
private theorem box30499_4_gram0_left_eq : splitChild? row30499Orientation.signs box30499_4_gram0_run0 0 0 5 10 (81179042792723) false = box30499_4_gram0_left := by decide +kernel

private def box30499_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_4_gram0_run0 0 0 5 10 (81179042792723) true).map Grid.toRows)
private def box30499_4_gram0_right : Option (Grid 12) := box30499_4_gram0_rightRows.map Grid.ofRows
private theorem box30499_4_gram0_right_eq : splitChild? row30499Orientation.signs box30499_4_gram0_run0 0 0 5 10 (81179042792723) true = box30499_4_gram0_right := by decide +kernel

private def box30499_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_4_gram0_left.bind (run row30499Orientation.signs 32 0xa195a975917591a4a194719495a275a274a2a592a972a152a942425195b792a7549792a542a59175719497a254a2a592a942425192a792a5917554a2a9424251549792a542a5719454a2a942425195b7549792a542a59175a95475625471712065a22150923095b765a792a75497a975907575a250a2))).map Grid.toRows)
private def box30499_4_gram1_run0 : Option (Grid 12) := box30499_4_gram1_run0Rows.map Grid.ofRows
private theorem box30499_4_gram1_run0_eq : (box30499_4_gram0_left.bind (run row30499Orientation.signs 32 0xa195a975917591a4a194719495a275a274a2a592a972a152a942425195b792a7549792a542a59175719497a254a2a592a942425192a792a5917554a2a9424251549792a542a5719454a2a942425195b7549792a542a59175a95475625471712065a22150923095b765a792a75497a975907575a250a2)) = box30499_4_gram1_run0 := by decide +kernel

private def box30499_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_4_gram1_run0.bind (run row30499Orientation.signs 27 0xa195a975917591a4a194719495a275a274a2a592a972a152a942425195b792a7549792a542a59175719497a254a2a592a942425192a7))).map Grid.toRows)
private def box30499_4_gram1_run32 : Option (Grid 12) := box30499_4_gram1_run32Rows.map Grid.ofRows
private theorem box30499_4_gram1_run32_eq : (box30499_4_gram1_run0.bind (run row30499Orientation.signs 27 0xa195a975917591a4a194719495a275a274a2a592a972a152a942425195b792a7549792a542a59175719497a254a2a592a942425192a7)) = box30499_4_gram1_run32 := by decide +kernel

private theorem box30499_4_gram1_run : box30499_4_gram0_left.bind (run row30499Orientation.signs 59 0xa195a975917591a4a194719495a275a274a2a592a972a152a942425195b792a7549792a542a59175719497a254a2a592a942425192a792a5917554a2a9424251549792a542a5719454a2a942425195b7549792a542a59175a95475625471712065a22150923095b765a792a75497a975907575a250a2) = box30499_4_gram1_run32 :=
  run_from_eq row30499Orientation.signs 32 27 0xa195a975917591a4a194719495a275a274a2a592a972a152a942425195b792a7549792a542a59175719497a254a2a592a942425192a792a5917554a2a9424251549792a542a5719454a2a942425195b7549792a542a59175a95475625471712065a22150923095b765a792a75497a975907575a250a2 box30499_4_gram1_run0_eq (box30499_4_gram1_run32_eq)

def box30499_4_gram1 : Tree 12 := .close 59 0xa195a975917591a4a194719495a275a274a2a592a972a152a942425195b792a7549792a542a59175719497a254a2a592a942425192a792a5917554a2a9424251549792a542a5719454a2a942425195b7549792a542a59175a95475625471712065a22150923095b765a792a75497a975907575a250a2
private theorem box30499_4_gram1_checked : box30499_4_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box30499_4_gram1_run (by decide +kernel)

private theorem box30499_4_gram2_run : box30499_4_gram0_right.bind (run row30499Orientation.signs 0 0x0) = box30499_4_gram0_right :=
  run_from_zero row30499Orientation.signs 0 box30499_4_gram0_right

private def box30499_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_4_gram0_right 0 0 5 10 (110653046990038) false).map Grid.toRows)
private def box30499_4_gram2_left : Option (Grid 12) := box30499_4_gram2_leftRows.map Grid.ofRows
private theorem box30499_4_gram2_left_eq : splitChild? row30499Orientation.signs box30499_4_gram0_right 0 0 5 10 (110653046990038) false = box30499_4_gram2_left := by decide +kernel

private def box30499_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_4_gram0_right 0 0 5 10 (110653046990038) true).map Grid.toRows)
private def box30499_4_gram2_right : Option (Grid 12) := box30499_4_gram2_rightRows.map Grid.ofRows
private theorem box30499_4_gram2_right_eq : splitChild? row30499Orientation.signs box30499_4_gram0_right 0 0 5 10 (110653046990038) true = box30499_4_gram2_right := by decide +kernel

private def box30499_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_4_gram2_left.bind (run row30499Orientation.signs 32 0x20a1a05121a0a150215050a850a2a05150a8a185a1b4a051812021a5b175a1b4a154817354717120b475b175a152547131602150712071945041215040a6917561a4719480635041643040a691756430a1207120312040ba4375b0a260724051215053a863a75497a387ba7587a286a270a250a2a0827562b05295b782a5b26575a265a2))).map Grid.toRows)
private def box30499_4_gram3_run0 : Option (Grid 12) := box30499_4_gram3_run0Rows.map Grid.ofRows
private theorem box30499_4_gram3_run0_eq : (box30499_4_gram2_left.bind (run row30499Orientation.signs 32 0x20a1a05121a0a150215050a850a2a05150a8a185a1b4a051812021a5b175a1b4a154817354717120b475b175a152547131602150712071945041215040a6917561a4719480635041643040a691756430a1207120312040ba4375b0a260724051215053a863a75497a387ba7587a286a270a250a2a0827562b05295b782a5b26575a265a2)) = box30499_4_gram3_run0 := by decide +kernel

private def box30499_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_4_gram3_run0.bind (run row30499Orientation.signs 32 0x20a1a05121a0a150215050a850a2a05150a8a185a1b4a051812021a5b175a1b4a154817354717120b475b175a152547131602150712071945041215040a6917561a47194))).map Grid.toRows)
private def box30499_4_gram3_run32 : Option (Grid 12) := box30499_4_gram3_run32Rows.map Grid.ofRows
private theorem box30499_4_gram3_run32_eq : (box30499_4_gram3_run0.bind (run row30499Orientation.signs 32 0x20a1a05121a0a150215050a850a2a05150a8a185a1b4a051812021a5b175a1b4a154817354717120b475b175a152547131602150712071945041215040a6917561a47194)) = box30499_4_gram3_run32 := by decide +kernel

private def box30499_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_4_gram3_run32.bind (run row30499Orientation.signs 2 0x20a1a051))).map Grid.toRows)
private def box30499_4_gram3_run64 : Option (Grid 12) := box30499_4_gram3_run64Rows.map Grid.ofRows
private theorem box30499_4_gram3_run64_eq : (box30499_4_gram3_run32.bind (run row30499Orientation.signs 2 0x20a1a051)) = box30499_4_gram3_run64 := by decide +kernel

private theorem box30499_4_gram3_run : box30499_4_gram2_left.bind (run row30499Orientation.signs 66 0x20a1a05121a0a150215050a850a2a05150a8a185a1b4a051812021a5b175a1b4a154817354717120b475b175a152547131602150712071945041215040a6917561a4719480635041643040a691756430a1207120312040ba4375b0a260724051215053a863a75497a387ba7587a286a270a250a2a0827562b05295b782a5b26575a265a2) = box30499_4_gram3_run64 :=
  run_from_eq row30499Orientation.signs 32 34 0x20a1a05121a0a150215050a850a2a05150a8a185a1b4a051812021a5b175a1b4a154817354717120b475b175a152547131602150712071945041215040a6917561a4719480635041643040a691756430a1207120312040ba4375b0a260724051215053a863a75497a387ba7587a286a270a250a2a0827562b05295b782a5b26575a265a2 box30499_4_gram3_run0_eq (run_from_eq row30499Orientation.signs 32 2 0x20a1a05121a0a150215050a850a2a05150a8a185a1b4a051812021a5b175a1b4a154817354717120b475b175a152547131602150712071945041215040a6917561a47194 box30499_4_gram3_run32_eq (box30499_4_gram3_run64_eq))

def box30499_4_gram3 : Tree 12 := .close 66 0x20a1a05121a0a150215050a850a2a05150a8a185a1b4a051812021a5b175a1b4a154817354717120b475b175a152547131602150712071945041215040a6917561a4719480635041643040a691756430a1207120312040ba4375b0a260724051215053a863a75497a387ba7587a286a270a250a2a0827562b05295b782a5b26575a265a2
private theorem box30499_4_gram3_checked : box30499_4_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30499_4_gram3_run (by decide +kernel)

private def box30499_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_4_gram2_right.bind (run row30499Orientation.signs 32 0x5420541050a840a6806386a260a2a0424051504142a0428040ba50a854b742a682b584a56475a0b480637562b05240515041b8a0b4a0541040ba50a865b754b763a78063b0a2a372ba627562405150a8a5b765b763a732a7b497b7a5b2a5a37565a254a250a2ba52))).map Grid.toRows)
private def box30499_4_gram4_run0 : Option (Grid 12) := box30499_4_gram4_run0Rows.map Grid.ofRows
private theorem box30499_4_gram4_run0_eq : (box30499_4_gram2_right.bind (run row30499Orientation.signs 32 0x5420541050a840a6806386a260a2a0424051504142a0428040ba50a854b742a682b584a56475a0b480637562b05240515041b8a0b4a0541040ba50a865b754b763a78063b0a2a372ba627562405150a8a5b765b763a732a7b497b7a5b2a5a37565a254a250a2ba52)) = box30499_4_gram4_run0 := by decide +kernel

private def box30499_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_4_gram4_run0.bind (run row30499Orientation.signs 20 0x5420541050a840a6806386a260a2a0424051504142a0428040ba50a854b742a682b584a56475a0b4))).map Grid.toRows)
private def box30499_4_gram4_run32 : Option (Grid 12) := box30499_4_gram4_run32Rows.map Grid.ofRows
private theorem box30499_4_gram4_run32_eq : (box30499_4_gram4_run0.bind (run row30499Orientation.signs 20 0x5420541050a840a6806386a260a2a0424051504142a0428040ba50a854b742a682b584a56475a0b4)) = box30499_4_gram4_run32 := by decide +kernel

private theorem box30499_4_gram4_run : box30499_4_gram2_right.bind (run row30499Orientation.signs 52 0x5420541050a840a6806386a260a2a0424051504142a0428040ba50a854b742a682b584a56475a0b480637562b05240515041b8a0b4a0541040ba50a865b754b763a78063b0a2a372ba627562405150a8a5b765b763a732a7b497b7a5b2a5a37565a254a250a2ba52) = box30499_4_gram4_run32 :=
  run_from_eq row30499Orientation.signs 32 20 0x5420541050a840a6806386a260a2a0424051504142a0428040ba50a854b742a682b584a56475a0b480637562b05240515041b8a0b4a0541040ba50a865b754b763a78063b0a2a372ba627562405150a8a5b765b763a732a7b497b7a5b2a5a37565a254a250a2ba52 box30499_4_gram4_run0_eq (box30499_4_gram4_run32_eq)

def box30499_4_gram4 : Tree 12 := .close 52 0x5420541050a840a6806386a260a2a0424051504142a0428040ba50a854b742a682b584a56475a0b480637562b05240515041b8a0b4a0541040ba50a865b754b763a78063b0a2a372ba627562405150a8a5b765b763a732a7b497b7a5b2a5a37565a254a250a2ba52
private theorem box30499_4_gram4_checked : box30499_4_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box30499_4_gram4_run (by decide +kernel)

def box30499_4_gram2 : Tree 12 := .split 0 0x0 5 10 (110653046990038) box30499_4_gram3 box30499_4_gram4
private theorem box30499_4_gram2_checked : box30499_4_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_4_gram2_run box30499_4_gram2_left_eq box30499_4_gram2_right_eq box30499_4_gram3_checked box30499_4_gram4_checked

def box30499_4_gram0 : Tree 12 := .split 21 0xa382a372326032a7a3826072326070a2a07295b765b742a7b497a38770a6328687a286a2a0828762a062 5 10 (81179042792723) box30499_4_gram1 box30499_4_gram2
private theorem box30499_4_gram0_checked : box30499_4_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_4_start = true :=
  Tree.checkToFrom_split_eq box30499_4_gram0_run box30499_4_gram0_left_eq box30499_4_gram0_right_eq box30499_4_gram1_checked box30499_4_gram2_checked

def box30499_4 : CoherenceTree 12 := .box box30499_4_gram0

theorem box30499_4_checked : box30499_4.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30499_4_gram0)
    box30499_4_start_eq box30499_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
