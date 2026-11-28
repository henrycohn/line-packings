module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.Bounds

/-! # Gram checks for row 29424 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram16_right.bind (run row29424Orientation.signs 1 0x8462))).map Grid.toRows)
private def box29424_12_gram66_run0 : Option (Grid 12) := box29424_12_gram66_run0Rows.map Grid.ofRows
private theorem box29424_12_gram66_run0_eq : (box29424_12_gram16_right.bind (run row29424Orientation.signs 1 0x8462)) = box29424_12_gram66_run0 := by decide +kernel

private theorem box29424_12_gram66_run : box29424_12_gram16_right.bind (run row29424Orientation.signs 1 0x8462) = box29424_12_gram66_run0 :=
  box29424_12_gram66_run0_eq

private def box29424_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram66_run0 0 0 0 8 (168707896347808) false).map Grid.toRows)
private def box29424_12_gram66_left : Option (Grid 12) := box29424_12_gram66_leftRows.map Grid.ofRows
private theorem box29424_12_gram66_left_eq : splitChild? row29424Orientation.signs box29424_12_gram66_run0 0 0 0 8 (168707896347808) false = box29424_12_gram66_left := by decide +kernel

private def box29424_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram66_run0 0 0 0 8 (168707896347808) true).map Grid.toRows)
private def box29424_12_gram66_right : Option (Grid 12) := box29424_12_gram66_rightRows.map Grid.ofRows
private theorem box29424_12_gram66_right_eq : splitChild? row29424Orientation.signs box29424_12_gram66_run0 0 0 0 8 (168707896347808) true = box29424_12_gram66_right := by decide +kernel

private def box29424_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram66_left.bind (run row29424Orientation.signs 3 0x814081308420))).map Grid.toRows)
private def box29424_12_gram67_run0 : Option (Grid 12) := box29424_12_gram67_run0Rows.map Grid.ofRows
private theorem box29424_12_gram67_run0_eq : (box29424_12_gram66_left.bind (run row29424Orientation.signs 3 0x814081308420)) = box29424_12_gram67_run0 := by decide +kernel

private theorem box29424_12_gram67_run : box29424_12_gram66_left.bind (run row29424Orientation.signs 3 0x814081308420) = box29424_12_gram67_run0 :=
  box29424_12_gram67_run0_eq

private def box29424_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram67_run0 0 0 2 4 (-64681897942837) false).map Grid.toRows)
private def box29424_12_gram67_left : Option (Grid 12) := box29424_12_gram67_leftRows.map Grid.ofRows
private theorem box29424_12_gram67_left_eq : splitChild? row29424Orientation.signs box29424_12_gram67_run0 0 0 2 4 (-64681897942837) false = box29424_12_gram67_left := by decide +kernel

private def box29424_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram67_run0 0 0 2 4 (-64681897942837) true).map Grid.toRows)
private def box29424_12_gram67_right : Option (Grid 12) := box29424_12_gram67_rightRows.map Grid.ofRows
private theorem box29424_12_gram67_right_eq : splitChild? row29424Orientation.signs box29424_12_gram67_run0 0 0 2 4 (-64681897942837) true = box29424_12_gram67_right := by decide +kernel

private def box29424_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram67_left.bind (run row29424Orientation.signs 3 0x217483418420))).map Grid.toRows)
private def box29424_12_gram68_run0 : Option (Grid 12) := box29424_12_gram68_run0Rows.map Grid.ofRows
private theorem box29424_12_gram68_run0_eq : (box29424_12_gram67_left.bind (run row29424Orientation.signs 3 0x217483418420)) = box29424_12_gram68_run0 := by decide +kernel

private theorem box29424_12_gram68_run : box29424_12_gram67_left.bind (run row29424Orientation.signs 3 0x217483418420) = box29424_12_gram68_run0 :=
  box29424_12_gram68_run0_eq

private def box29424_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram68_run0 0 0 0 8 (148766569557392) false).map Grid.toRows)
private def box29424_12_gram68_left : Option (Grid 12) := box29424_12_gram68_leftRows.map Grid.ofRows
private theorem box29424_12_gram68_left_eq : splitChild? row29424Orientation.signs box29424_12_gram68_run0 0 0 0 8 (148766569557392) false = box29424_12_gram68_left := by decide +kernel

private def box29424_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram68_run0 0 0 0 8 (148766569557392) true).map Grid.toRows)
private def box29424_12_gram68_right : Option (Grid 12) := box29424_12_gram68_rightRows.map Grid.ofRows
private theorem box29424_12_gram68_right_eq : splitChild? row29424Orientation.signs box29424_12_gram68_run0 0 0 0 8 (148766569557392) true = box29424_12_gram68_right := by decide +kernel

private def box29424_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram68_left.bind (run row29424Orientation.signs 32 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b32163216021734071404230213083203210a287a186b165a2846174a67270627642604297328732913265819281862160219740734042302130832081203210a28461749782b7627642714270428732913290329281b2618740734071408430423021308320812032107082948087403240214084302130904194803280834081408420))).map Grid.toRows)
private def box29424_12_gram69_run0 : Option (Grid 12) := box29424_12_gram69_run0Rows.map Grid.ofRows
private theorem box29424_12_gram69_run0_eq : (box29424_12_gram68_left.bind (run row29424Orientation.signs 32 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b32163216021734071404230213083203210a287a186b165a2846174a67270627642604297328732913265819281862160219740734042302130832081203210a28461749782b7627642714270428732913290329281b2618740734071408430423021308320812032107082948087403240214084302130904194803280834081408420)) = box29424_12_gram69_run0 := by decide +kernel

private def box29424_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram69_run0.bind (run row29424Orientation.signs 32 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b32163216021734071404230213083203210a287a186b165a2846174a67270627642604297328732913265819281862160219740734042302130832081203210a2846174))).map Grid.toRows)
private def box29424_12_gram69_run32 : Option (Grid 12) := box29424_12_gram69_run32Rows.map Grid.ofRows
private theorem box29424_12_gram69_run32_eq : (box29424_12_gram69_run0.bind (run row29424Orientation.signs 32 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b32163216021734071404230213083203210a287a186b165a2846174a67270627642604297328732913265819281862160219740734042302130832081203210a2846174)) = box29424_12_gram69_run32 := by decide +kernel

private def box29424_12_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram69_run32.bind (run row29424Orientation.signs 32 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b3216321))).map Grid.toRows)
private def box29424_12_gram69_run64 : Option (Grid 12) := box29424_12_gram69_run64Rows.map Grid.ofRows
private theorem box29424_12_gram69_run64_eq : (box29424_12_gram69_run32.bind (run row29424Orientation.signs 32 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b3216321)) = box29424_12_gram69_run64 := by decide +kernel

private def box29424_12_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram69_run64.bind (run row29424Orientation.signs 28 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a68270627642604297329132))).map Grid.toRows)
private def box29424_12_gram69_run96 : Option (Grid 12) := box29424_12_gram69_run96Rows.map Grid.ofRows
private theorem box29424_12_gram69_run96_eq : (box29424_12_gram69_run64.bind (run row29424Orientation.signs 28 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a68270627642604297329132)) = box29424_12_gram69_run96 := by decide +kernel

private theorem box29424_12_gram69_run : box29424_12_gram68_left.bind (run row29424Orientation.signs 124 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b32163216021734071404230213083203210a287a186b165a2846174a67270627642604297328732913265819281862160219740734042302130832081203210a28461749782b7627642714270428732913290329281b2618740734071408430423021308320812032107082948087403240214084302130904194803280834081408420) = box29424_12_gram69_run96 :=
  run_from_eq row29424Orientation.signs 32 92 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b32163216021734071404230213083203210a287a186b165a2846174a67270627642604297328732913265819281862160219740734042302130832081203210a28461749782b7627642714270428732913290329281b2618740734071408430423021308320812032107082948087403240214084302130904194803280834081408420 box29424_12_gram69_run0_eq (run_from_eq row29424Orientation.signs 32 60 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b32163216021734071404230213083203210a287a186b165a2846174a67270627642604297328732913265819281862160219740734042302130832081203210a2846174 box29424_12_gram69_run32_eq (run_from_eq row29424Orientation.signs 32 28 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b3216321 box29424_12_gram69_run64_eq (box29424_12_gram69_run96_eq)))

def box29424_12_gram69 : Tree 12 := .close 124 0x916296b1923191b6b1a56174ba73b7637642a371962163217340714042303210a398b397a1866174a673b763a682706276426042973291329281862163216021a970a3707340714042302130832081203210a398a098b397a0876174b7639043a0827062764260429732873291329281a9719421b32163216021734071404230213083203210a287a186b165a2846174a67270627642604297328732913265819281862160219740734042302130832081203210a28461749782b7627642714270428732913290329281b2618740734071408430423021308320812032107082948087403240214084302130904194803280834081408420
private theorem box29424_12_gram69_checked : box29424_12_gram69.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram69_run (by decide +kernel)

private def box29424_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram68_right.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b7639621a398a198b397b76376429732913292816321a970734071404230213081203210a098b3976174b763a08270828742764297328732913290329281b3216321734042302130812032109740213083203210b165a2846174b762764291329032928197313240714021404230812032107082b26132419480874021408430831090419480218081408420))).map Grid.toRows)
private def box29424_12_gram70_run0 : Option (Grid 12) := box29424_12_gram70_run0Rows.map Grid.ofRows
private theorem box29424_12_gram70_run0_eq : (box29424_12_gram68_right.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b7639621a398a198b397b76376429732913292816321a970734071404230213081203210a098b3976174b763a08270828742764297328732913290329281b3216321734042302130812032109740213083203210b165a2846174b762764291329032928197313240714021404230812032107082b26132419480874021408430831090419480218081408420)) = box29424_12_gram70_run0 := by decide +kernel

private def box29424_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram70_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b7639621a398a198b397b76376429732913292816321a970734071404230213081203210a098b3976174b763a08270828742764297328732913290329281b321632173404230213081203210))).map Grid.toRows)
private def box29424_12_gram70_run32 : Option (Grid 12) := box29424_12_gram70_run32Rows.map Grid.ofRows
private theorem box29424_12_gram70_run32_eq : (box29424_12_gram70_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b7639621a398a198b397b76376429732913292816321a970734071404230213081203210a098b3976174b763a08270828742764297328732913290329281b321632173404230213081203210)) = box29424_12_gram70_run32 := by decide +kernel

private def box29424_12_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram70_run32.bind (run row29424Orientation.signs 10 0x91b6b1a56174ba73b7639621a398a198b397b763))).map Grid.toRows)
private def box29424_12_gram70_run64 : Option (Grid 12) := box29424_12_gram70_run64Rows.map Grid.ofRows
private theorem box29424_12_gram70_run64_eq : (box29424_12_gram70_run32.bind (run row29424Orientation.signs 10 0x91b6b1a56174ba73b7639621a398a198b397b763)) = box29424_12_gram70_run64 := by decide +kernel

private theorem box29424_12_gram70_run : box29424_12_gram68_right.bind (run row29424Orientation.signs 74 0x91b6b1a56174ba73b7639621a398a198b397b76376429732913292816321a970734071404230213081203210a098b3976174b763a08270828742764297328732913290329281b3216321734042302130812032109740213083203210b165a2846174b762764291329032928197313240714021404230812032107082b26132419480874021408430831090419480218081408420) = box29424_12_gram70_run64 :=
  run_from_eq row29424Orientation.signs 32 42 0x91b6b1a56174ba73b7639621a398a198b397b76376429732913292816321a970734071404230213081203210a098b3976174b763a08270828742764297328732913290329281b3216321734042302130812032109740213083203210b165a2846174b762764291329032928197313240714021404230812032107082b26132419480874021408430831090419480218081408420 box29424_12_gram70_run0_eq (run_from_eq row29424Orientation.signs 32 10 0x91b6b1a56174ba73b7639621a398a198b397b76376429732913292816321a970734071404230213081203210a098b3976174b763a08270828742764297328732913290329281b321632173404230213081203210 box29424_12_gram70_run32_eq (box29424_12_gram70_run64_eq))

def box29424_12_gram70 : Tree 12 := .close 74 0x91b6b1a56174ba73b7639621a398a198b397b76376429732913292816321a970734071404230213081203210a098b3976174b763a08270828742764297328732913290329281b3216321734042302130812032109740213083203210b165a2846174b762764291329032928197313240714021404230812032107082b26132419480874021408430831090419480218081408420
private theorem box29424_12_gram70_checked : box29424_12_gram70.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box29424_12_gram70_run (by decide +kernel)

def box29424_12_gram68 : Tree 12 := .split 3 0x217483418420 0 8 (148766569557392) box29424_12_gram69 box29424_12_gram70
private theorem box29424_12_gram68_checked : box29424_12_gram68.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box29424_12_gram68_run box29424_12_gram68_left_eq box29424_12_gram68_right_eq box29424_12_gram69_checked box29424_12_gram70_checked

private def box29424_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram67_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_12_gram71_run0 : Option (Grid 12) := box29424_12_gram71_run0Rows.map Grid.ofRows
private theorem box29424_12_gram71_run0_eq : (box29424_12_gram67_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_12_gram71_run0 := by decide +kernel

private theorem box29424_12_gram71_run : box29424_12_gram67_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_12_gram71_run0 :=
  box29424_12_gram71_run0_eq

def box29424_12_gram71 : Tree 12 := .close 1 0x7642
private theorem box29424_12_gram71_checked : box29424_12_gram71.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box29424_12_gram71_run (by decide +kernel)

def box29424_12_gram67 : Tree 12 := .split 3 0x814081308420 2 4 (-64681897942837) box29424_12_gram68 box29424_12_gram71
private theorem box29424_12_gram67_checked : box29424_12_gram67.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box29424_12_gram67_run box29424_12_gram67_left_eq box29424_12_gram67_right_eq box29424_12_gram68_checked box29424_12_gram71_checked

private theorem box29424_12_gram72_run : box29424_12_gram66_right.bind (run row29424Orientation.signs 0 0x0) = box29424_12_gram66_right :=
  run_from_zero row29424Orientation.signs 0 box29424_12_gram66_right

private def box29424_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram66_right 0 0 2 4 (-64681897942837) false).map Grid.toRows)
private def box29424_12_gram72_left : Option (Grid 12) := box29424_12_gram72_leftRows.map Grid.ofRows
private theorem box29424_12_gram72_left_eq : splitChild? row29424Orientation.signs box29424_12_gram66_right 0 0 2 4 (-64681897942837) false = box29424_12_gram72_left := by decide +kernel

private def box29424_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram66_right 0 0 2 4 (-64681897942837) true).map Grid.toRows)
private def box29424_12_gram72_right : Option (Grid 12) := box29424_12_gram72_rightRows.map Grid.ofRows
private theorem box29424_12_gram72_right_eq : splitChild? row29424Orientation.signs box29424_12_gram66_right 0 0 2 4 (-64681897942837) true = box29424_12_gram72_right := by decide +kernel

private def box29424_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram72_left.bind (run row29424Orientation.signs 1 0x2174))).map Grid.toRows)
private def box29424_12_gram73_run0 : Option (Grid 12) := box29424_12_gram73_run0Rows.map Grid.ofRows
private theorem box29424_12_gram73_run0_eq : (box29424_12_gram72_left.bind (run row29424Orientation.signs 1 0x2174)) = box29424_12_gram73_run0 := by decide +kernel

private theorem box29424_12_gram73_run : box29424_12_gram72_left.bind (run row29424Orientation.signs 1 0x2174) = box29424_12_gram73_run0 :=
  box29424_12_gram73_run0_eq

private def box29424_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram73_run0 0 0 0 8 (188649223138224) false).map Grid.toRows)
private def box29424_12_gram73_left : Option (Grid 12) := box29424_12_gram73_leftRows.map Grid.ofRows
private theorem box29424_12_gram73_left_eq : splitChild? row29424Orientation.signs box29424_12_gram73_run0 0 0 0 8 (188649223138224) false = box29424_12_gram73_left := by decide +kernel

private def box29424_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram73_run0 0 0 0 8 (188649223138224) true).map Grid.toRows)
private def box29424_12_gram73_right : Option (Grid 12) := box29424_12_gram73_rightRows.map Grid.ofRows
private theorem box29424_12_gram73_right_eq : splitChild? row29424Orientation.signs box29424_12_gram73_run0 0 0 0 8 (188649223138224) true = box29424_12_gram73_right := by decide +kernel

private def box29424_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram73_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b16561747082874276428732913281328032928196216321a97073408140714042308130213083203210a09865846174a08290827082764297328732913290328032928181302130832032109740874073403240714021408430423032109043908270829781948192818741324187408340214084308130a28483412180814081308420))).map Grid.toRows)
private def box29424_12_gram74_run0 : Option (Grid 12) := box29424_12_gram74_run0Rows.map Grid.ofRows
private theorem box29424_12_gram74_run0_eq : (box29424_12_gram73_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b16561747082874276428732913281328032928196216321a97073408140714042308130213083203210a09865846174a08290827082764297328732913290328032928181302130832032109740874073403240714021408430423032109043908270829781948192818741324187408340214084308130a28483412180814081308420)) = box29424_12_gram74_run0 := by decide +kernel

private def box29424_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram74_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b16561747082874276428732913281328032928196216321a97073408140714042308130213083203210a09865846174a082908270827642973287329132903280329281))).map Grid.toRows)
private def box29424_12_gram74_run32 : Option (Grid 12) := box29424_12_gram74_run32Rows.map Grid.ofRows
private theorem box29424_12_gram74_run32_eq : (box29424_12_gram74_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b16561747082874276428732913281328032928196216321a97073408140714042308130213083203210a09865846174a082908270827642973287329132903280329281)) = box29424_12_gram74_run32 := by decide +kernel

private def box29424_12_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram74_run32.bind (run row29424Orientation.signs 25 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b1656174))).map Grid.toRows)
private def box29424_12_gram74_run64 : Option (Grid 12) := box29424_12_gram74_run64Rows.map Grid.ofRows
private theorem box29424_12_gram74_run64_eq : (box29424_12_gram74_run32.bind (run row29424Orientation.signs 25 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b1656174)) = box29424_12_gram74_run64 := by decide +kernel

private theorem box29424_12_gram74_run : box29424_12_gram73_left.bind (run row29424Orientation.signs 89 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b16561747082874276428732913281328032928196216321a97073408140714042308130213083203210a09865846174a08290827082764297328732913290328032928181302130832032109740874073403240714021408430423032109043908270829781948192818741324187408340214084308130a28483412180814081308420) = box29424_12_gram74_run64 :=
  run_from_eq row29424Orientation.signs 32 57 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b16561747082874276428732913281328032928196216321a97073408140714042308130213083203210a09865846174a08290827082764297328732913290328032928181302130832032109740874073403240714021408430423032109043908270829781948192818741324187408340214084308130a28483412180814081308420 box29424_12_gram74_run0_eq (run_from_eq row29424Orientation.signs 32 25 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b16561747082874276428732913281328032928196216321a97073408140714042308130213083203210a09865846174a082908270827642973287329132903280329281 box29424_12_gram74_run32_eq (box29424_12_gram74_run64_eq))

def box29424_12_gram74 : Tree 12 := .close 89 0x91b6b1a56174ba73b763b392764291329281b261962163217340814071404230213084203210a398a198b396b196b16561747082874276428732913281328032928196216321a97073408140714042308130213083203210a09865846174a08290827082764297328732913290328032928181302130832032109740874073403240714021408430423032109043908270829781948192818741324187408340214084308130a28483412180814081308420
private theorem box29424_12_gram74_checked : box29424_12_gram74.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram73_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram74_run (by decide +kernel)

private def box29424_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram73_right.bind (run row29424Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29424_12_gram75_run0 : Option (Grid 12) := box29424_12_gram75_run0Rows.map Grid.ofRows
private theorem box29424_12_gram75_run0_eq : (box29424_12_gram73_right.bind (run row29424Orientation.signs 2 0x81308320)) = box29424_12_gram75_run0 := by decide +kernel

private theorem box29424_12_gram75_run : box29424_12_gram73_right.bind (run row29424Orientation.signs 2 0x81308320) = box29424_12_gram75_run0 :=
  box29424_12_gram75_run0_eq

private def box29424_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram75_run0 0 0 2 4 (-83728766172027) false).map Grid.toRows)
private def box29424_12_gram75_left : Option (Grid 12) := box29424_12_gram75_leftRows.map Grid.ofRows
private theorem box29424_12_gram75_left_eq : splitChild? row29424Orientation.signs box29424_12_gram75_run0 0 0 2 4 (-83728766172027) false = box29424_12_gram75_left := by decide +kernel

private def box29424_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram75_run0 0 0 2 4 (-83728766172027) true).map Grid.toRows)
private def box29424_12_gram75_right : Option (Grid 12) := box29424_12_gram75_rightRows.map Grid.ofRows
private theorem box29424_12_gram75_right_eq : splitChild? row29424Orientation.signs box29424_12_gram75_run0 0 0 2 4 (-83728766172027) true = box29424_12_gram75_right := by decide +kernel

private def box29424_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram75_left.bind (run row29424Orientation.signs 5 0x80438341843181408420))).map Grid.toRows)
private def box29424_12_gram76_run0 : Option (Grid 12) := box29424_12_gram76_run0Rows.map Grid.ofRows
private theorem box29424_12_gram76_run0_eq : (box29424_12_gram75_left.bind (run row29424Orientation.signs 5 0x80438341843181408420)) = box29424_12_gram76_run0 := by decide +kernel

private theorem box29424_12_gram76_run : box29424_12_gram75_left.bind (run row29424Orientation.signs 5 0x80438341843181408420) = box29424_12_gram76_run0 :=
  box29424_12_gram76_run0_eq

def box29424_12_gram76 : Tree 12 := .close 5 0x80438341843181408420
private theorem box29424_12_gram76_checked : box29424_12_gram76.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram76_run (by decide +kernel)

private def box29424_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram75_right.bind (run row29424Orientation.signs 4 0x3180834081408420))).map Grid.toRows)
private def box29424_12_gram77_run0 : Option (Grid 12) := box29424_12_gram77_run0Rows.map Grid.ofRows
private theorem box29424_12_gram77_run0_eq : (box29424_12_gram75_right.bind (run row29424Orientation.signs 4 0x3180834081408420)) = box29424_12_gram77_run0 := by decide +kernel

private theorem box29424_12_gram77_run : box29424_12_gram75_right.bind (run row29424Orientation.signs 4 0x3180834081408420) = box29424_12_gram77_run0 :=
  box29424_12_gram77_run0_eq

def box29424_12_gram77 : Tree 12 := .close 4 0x3180834081408420
private theorem box29424_12_gram77_checked : box29424_12_gram77.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box29424_12_gram77_run (by decide +kernel)

def box29424_12_gram75 : Tree 12 := .split 2 0x81308320 2 4 (-83728766172027) box29424_12_gram76 box29424_12_gram77
private theorem box29424_12_gram75_checked : box29424_12_gram75.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram75_run box29424_12_gram75_left_eq box29424_12_gram75_right_eq box29424_12_gram76_checked box29424_12_gram77_checked

def box29424_12_gram73 : Tree 12 := .split 1 0x2174 0 8 (188649223138224) box29424_12_gram74 box29424_12_gram75
private theorem box29424_12_gram73_checked : box29424_12_gram73.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram72_left = true :=
  Tree.checkToFrom_split_eq box29424_12_gram73_run box29424_12_gram73_left_eq box29424_12_gram73_right_eq box29424_12_gram74_checked box29424_12_gram75_checked

private def box29424_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram72_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_12_gram78_run0 : Option (Grid 12) := box29424_12_gram78_run0Rows.map Grid.ofRows
private theorem box29424_12_gram78_run0_eq : (box29424_12_gram72_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_12_gram78_run0 := by decide +kernel

private theorem box29424_12_gram78_run : box29424_12_gram72_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_12_gram78_run0 :=
  box29424_12_gram78_run0_eq

def box29424_12_gram78 : Tree 12 := .close 1 0x7642
private theorem box29424_12_gram78_checked : box29424_12_gram78.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box29424_12_gram78_run (by decide +kernel)

def box29424_12_gram72 : Tree 12 := .split 0 0x0 2 4 (-64681897942837) box29424_12_gram73 box29424_12_gram78
private theorem box29424_12_gram72_checked : box29424_12_gram72.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram72_run box29424_12_gram72_left_eq box29424_12_gram72_right_eq box29424_12_gram73_checked box29424_12_gram78_checked

def box29424_12_gram66 : Tree 12 := .split 1 0x8462 0 8 (168707896347808) box29424_12_gram67 box29424_12_gram72
theorem box29424_12_gram66_checked : box29424_12_gram66.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram66_run box29424_12_gram66_left_eq box29424_12_gram66_right_eq box29424_12_gram67_checked box29424_12_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
