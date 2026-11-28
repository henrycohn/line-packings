module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram3143_run : box27686_30_gram3142_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3142_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3142_left

private def box27686_30_gram3143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3142_left 0 0 1 7 (-72906672768509) false).map Grid.toRows)
private def box27686_30_gram3143_left : Option (Grid 12) := box27686_30_gram3143_leftRows.map Grid.ofRows
private theorem box27686_30_gram3143_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3142_left 0 0 1 7 (-72906672768509) false = box27686_30_gram3143_left := by decide +kernel

private def box27686_30_gram3143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3142_left 0 0 1 7 (-72906672768509) true).map Grid.toRows)
private def box27686_30_gram3143_right : Option (Grid 12) := box27686_30_gram3143_rightRows.map Grid.ofRows
private theorem box27686_30_gram3143_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3142_left 0 0 1 7 (-72906672768509) true = box27686_30_gram3143_right := by decide +kernel

private def box27686_30_gram3144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3143_left.bind (run row27686Orientation.signs 5 0x81a7713287a132718731))).map Grid.toRows)
private def box27686_30_gram3144_run0 : Option (Grid 12) := box27686_30_gram3144_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3144_run0_eq : (box27686_30_gram3143_left.bind (run row27686Orientation.signs 5 0x81a7713287a132718731)) = box27686_30_gram3144_run0 := by decide +kernel

private theorem box27686_30_gram3144_run : box27686_30_gram3143_left.bind (run row27686Orientation.signs 5 0x81a7713287a132718731) = box27686_30_gram3144_run0 :=
  box27686_30_gram3144_run0_eq

def box27686_30_gram3144 : Tree 12 := .close 5 0x81a7713287a132718731
private theorem box27686_30_gram3144_checked : box27686_30_gram3144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3143_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3144_run (by decide +kernel)

private def box27686_30_gram3145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3143_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_30_gram3145_run0 : Option (Grid 12) := box27686_30_gram3145_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3145_run0_eq : (box27686_30_gram3143_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_30_gram3145_run0 := by decide +kernel

private theorem box27686_30_gram3145_run : box27686_30_gram3143_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_30_gram3145_run0 :=
  box27686_30_gram3145_run0_eq

private def box27686_30_gram3145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3145_run0 0 0 3 7 (139124545699893) false).map Grid.toRows)
private def box27686_30_gram3145_left : Option (Grid 12) := box27686_30_gram3145_leftRows.map Grid.ofRows
private theorem box27686_30_gram3145_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3145_run0 0 0 3 7 (139124545699893) false = box27686_30_gram3145_left := by decide +kernel

private def box27686_30_gram3145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3145_run0 0 0 3 7 (139124545699893) true).map Grid.toRows)
private def box27686_30_gram3145_right : Option (Grid 12) := box27686_30_gram3145_rightRows.map Grid.ofRows
private theorem box27686_30_gram3145_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3145_run0 0 0 3 7 (139124545699893) true = box27686_30_gram3145_right := by decide +kernel

private def box27686_30_gram3146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3145_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_30_gram3146_run0 : Option (Grid 12) := box27686_30_gram3146_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3146_run0_eq : (box27686_30_gram3145_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram3146_run0 := by decide +kernel

private theorem box27686_30_gram3146_run : box27686_30_gram3145_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram3146_run0 :=
  box27686_30_gram3146_run0_eq

private def box27686_30_gram3146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3146_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram3146_left : Option (Grid 12) := box27686_30_gram3146_leftRows.map Grid.ofRows
private theorem box27686_30_gram3146_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3146_run0 0 0 1 10 (52331092921398) false = box27686_30_gram3146_left := by decide +kernel

private def box27686_30_gram3146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3146_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram3146_right : Option (Grid 12) := box27686_30_gram3146_rightRows.map Grid.ofRows
private theorem box27686_30_gram3146_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3146_run0 0 0 1 10 (52331092921398) true = box27686_30_gram3146_right := by decide +kernel

private def box27686_30_gram3147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3146_left.bind (run row27686Orientation.signs 32 0x97b6b79276929672b781b2819731923192a021a0a9809780b180b09881a7b197a08791837183b083708381737653637287a175a1b7817381a0817081a2718271a071983197318731803198309174b7839783718382738173807387a1))).map Grid.toRows)
private def box27686_30_gram3147_run0 : Option (Grid 12) := box27686_30_gram3147_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3147_run0_eq : (box27686_30_gram3146_left.bind (run row27686Orientation.signs 32 0x97b6b79276929672b781b2819731923192a021a0a9809780b180b09881a7b197a08791837183b083708381737653637287a175a1b7817381a0817081a2718271a071983197318731803198309174b7839783718382738173807387a1)) = box27686_30_gram3147_run0 := by decide +kernel

private def box27686_30_gram3147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3147_run0.bind (run row27686Orientation.signs 14 0x97b6b79276929672b781b2819731923192a021a0a9809780b180b098))).map Grid.toRows)
private def box27686_30_gram3147_run32 : Option (Grid 12) := box27686_30_gram3147_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3147_run32_eq : (box27686_30_gram3147_run0.bind (run row27686Orientation.signs 14 0x97b6b79276929672b781b2819731923192a021a0a9809780b180b098)) = box27686_30_gram3147_run32 := by decide +kernel

private theorem box27686_30_gram3147_run : box27686_30_gram3146_left.bind (run row27686Orientation.signs 46 0x97b6b79276929672b781b2819731923192a021a0a9809780b180b09881a7b197a08791837183b083708381737653637287a175a1b7817381a0817081a2718271a071983197318731803198309174b7839783718382738173807387a1) = box27686_30_gram3147_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x97b6b79276929672b781b2819731923192a021a0a9809780b180b09881a7b197a08791837183b083708381737653637287a175a1b7817381a0817081a2718271a071983197318731803198309174b7839783718382738173807387a1 box27686_30_gram3147_run0_eq (box27686_30_gram3147_run32_eq)

def box27686_30_gram3147 : Tree 12 := .close 46 0x97b6b79276929672b781b2819731923192a021a0a9809780b180b09881a7b197a08791837183b083708381737653637287a175a1b7817381a0817081a2718271a071983197318731803198309174b7839783718382738173807387a1
private theorem box27686_30_gram3147_checked : box27686_30_gram3147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3146_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3147_run (by decide +kernel)

private def box27686_30_gram3148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3146_right.bind (run row27686Orientation.signs 16 0x98319830b0a881738073914387a1a0814371a071b783718370838173807387a1))).map Grid.toRows)
private def box27686_30_gram3148_run0 : Option (Grid 12) := box27686_30_gram3148_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3148_run0_eq : (box27686_30_gram3146_right.bind (run row27686Orientation.signs 16 0x98319830b0a881738073914387a1a0814371a071b783718370838173807387a1)) = box27686_30_gram3148_run0 := by decide +kernel

private theorem box27686_30_gram3148_run : box27686_30_gram3146_right.bind (run row27686Orientation.signs 16 0x98319830b0a881738073914387a1a0814371a071b783718370838173807387a1) = box27686_30_gram3148_run0 :=
  box27686_30_gram3148_run0_eq

private def box27686_30_gram3148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3148_run0 0 0 3 7 (127392946700546) false).map Grid.toRows)
private def box27686_30_gram3148_left : Option (Grid 12) := box27686_30_gram3148_leftRows.map Grid.ofRows
private theorem box27686_30_gram3148_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3148_run0 0 0 3 7 (127392946700546) false = box27686_30_gram3148_left := by decide +kernel

private def box27686_30_gram3148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3148_run0 0 0 3 7 (127392946700546) true).map Grid.toRows)
private def box27686_30_gram3148_right : Option (Grid 12) := box27686_30_gram3148_rightRows.map Grid.ofRows
private theorem box27686_30_gram3148_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3148_run0 0 0 3 7 (127392946700546) true = box27686_30_gram3148_right := by decide +kernel

private def box27686_30_gram3149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3148_left.bind (run row27686Orientation.signs 25 0x9831a9802130b781b19771838173807387a1b781b197b781873190317031b1803270b0989783918371837083817380737031))).map Grid.toRows)
private def box27686_30_gram3149_run0 : Option (Grid 12) := box27686_30_gram3149_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3149_run0_eq : (box27686_30_gram3148_left.bind (run row27686Orientation.signs 25 0x9831a9802130b781b19771838173807387a1b781b197b781873190317031b1803270b0989783918371837083817380737031)) = box27686_30_gram3149_run0 := by decide +kernel

private theorem box27686_30_gram3149_run : box27686_30_gram3148_left.bind (run row27686Orientation.signs 25 0x9831a9802130b781b19771838173807387a1b781b197b781873190317031b1803270b0989783918371837083817380737031) = box27686_30_gram3149_run0 :=
  box27686_30_gram3149_run0_eq

private def box27686_30_gram3149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3149_run0 0 0 1 10 (63558453405296) false).map Grid.toRows)
private def box27686_30_gram3149_left : Option (Grid 12) := box27686_30_gram3149_leftRows.map Grid.ofRows
private theorem box27686_30_gram3149_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3149_run0 0 0 1 10 (63558453405296) false = box27686_30_gram3149_left := by decide +kernel

private def box27686_30_gram3149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3149_run0 0 0 1 10 (63558453405296) true).map Grid.toRows)
private def box27686_30_gram3149_right : Option (Grid 12) := box27686_30_gram3149_rightRows.map Grid.ofRows
private theorem box27686_30_gram3149_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3149_run0 0 0 1 10 (63558453405296) true = box27686_30_gram3149_right := by decide +kernel

private def box27686_30_gram3150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3149_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b2819831b19797839183718370838273817387a1))).map Grid.toRows)
private def box27686_30_gram3150_run0 : Option (Grid 12) := box27686_30_gram3150_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3150_run0_eq : (box27686_30_gram3149_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b2819831b19797839183718370838273817387a1)) = box27686_30_gram3150_run0 := by decide +kernel

private theorem box27686_30_gram3150_run : box27686_30_gram3149_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b2819831b19797839183718370838273817387a1) = box27686_30_gram3150_run0 :=
  box27686_30_gram3150_run0_eq

def box27686_30_gram3150 : Tree 12 := .close 13 0x90b8b072b781b2819831b19797839183718370838273817387a1
private theorem box27686_30_gram3150_checked : box27686_30_gram3150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3149_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3150_run (by decide +kernel)

private def box27686_30_gram3151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3149_right.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a98096b7b1979783918371837083827381738073b7927692967287a182a1b781b281a081a971a2719831973187319031703192a021a0a9803270b1979783918371837083827381738073b79287a1b781b281a081a971a2719831973187319031703192a0a9803270b197978391837183708382738173807387a182a1a081a971a271))).map Grid.toRows)
private def box27686_30_gram3151_run0 : Option (Grid 12) := box27686_30_gram3151_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3151_run0_eq : (box27686_30_gram3149_right.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a98096b7b1979783918371837083827381738073b7927692967287a182a1b781b281a081a971a2719831973187319031703192a021a0a9803270b1979783918371837083827381738073b79287a1b781b281a081a971a2719831973187319031703192a0a9803270b197978391837183708382738173807387a182a1a081a971a271)) = box27686_30_gram3151_run0 := by decide +kernel

private def box27686_30_gram3151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3151_run0.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a98096b7b1979783918371837083827381738073b7927692967287a182a1b781b281a081a971a2719831973187319031703192a021a0a9803270b197978391837183))).map Grid.toRows)
private def box27686_30_gram3151_run32 : Option (Grid 12) := box27686_30_gram3151_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3151_run32_eq : (box27686_30_gram3151_run0.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a98096b7b1979783918371837083827381738073b7927692967287a182a1b781b281a081a971a2719831973187319031703192a021a0a9803270b197978391837183)) = box27686_30_gram3151_run32 := by decide +kernel

private def box27686_30_gram3151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3151_run32.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a980))).map Grid.toRows)
private def box27686_30_gram3151_run64 : Option (Grid 12) := box27686_30_gram3151_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3151_run64_eq : (box27686_30_gram3151_run32.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a980)) = box27686_30_gram3151_run64 := by decide +kernel

private def box27686_30_gram3151_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3151_run64.bind (run row27686Orientation.signs 15 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083))).map Grid.toRows)
private def box27686_30_gram3151_run96 : Option (Grid 12) := box27686_30_gram3151_run96Rows.map Grid.ofRows
private theorem box27686_30_gram3151_run96_eq : (box27686_30_gram3151_run64.bind (run row27686Orientation.signs 15 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083)) = box27686_30_gram3151_run96 := by decide +kernel

private theorem box27686_30_gram3151_run : box27686_30_gram3149_right.bind (run row27686Orientation.signs 111 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a98096b7b1979783918371837083827381738073b7927692967287a182a1b781b281a081a971a2719831973187319031703192a021a0a9803270b1979783918371837083827381738073b79287a1b781b281a081a971a2719831973187319031703192a0a9803270b197978391837183708382738173807387a182a1a081a971a271) = box27686_30_gram3151_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a98096b7b1979783918371837083827381738073b7927692967287a182a1b781b281a081a971a2719831973187319031703192a021a0a9803270b1979783918371837083827381738073b79287a1b781b281a081a971a2719831973187319031703192a0a9803270b197978391837183708382738173807387a182a1a081a971a271 box27686_30_gram3151_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a98096b7b1979783918371837083827381738073b7927692967287a182a1b781b281a081a971a2719831973187319031703192a021a0a9803270b197978391837183 box27686_30_gram3151_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a980 box27686_30_gram3151_run64_eq (box27686_30_gram3151_run96_eq)))

def box27686_30_gram3151 : Tree 12 := .close 111 0x80b990b8b072b781b180b062609776926072b28196b7b197978371837083827381738073b7927692967287a182a1b781b281703192a021a0a9803270b09896b7b197b79276929672b781b281a081a271983197318731903192a021a0a98096b7b1979783918371837083827381738073b7927692967287a182a1b781b281a081a971a2719831973187319031703192a021a0a9803270b1979783918371837083827381738073b79287a1b781b281a081a971a2719831973187319031703192a0a9803270b197978391837183708382738173807387a182a1a081a971a271
private theorem box27686_30_gram3151_checked : box27686_30_gram3151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3149_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3151_run (by decide +kernel)

def box27686_30_gram3149 : Tree 12 := .split 25 0x9831a9802130b781b19771838173807387a1b781b197b781873190317031b1803270b0989783918371837083817380737031 1 10 (63558453405296) box27686_30_gram3150 box27686_30_gram3151
private theorem box27686_30_gram3149_checked : box27686_30_gram3149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3148_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3149_run box27686_30_gram3149_left_eq box27686_30_gram3149_right_eq box27686_30_gram3150_checked box27686_30_gram3151_checked

private def box27686_30_gram3152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3148_right.bind (run row27686Orientation.signs 4 0x9174978371838731))).map Grid.toRows)
private def box27686_30_gram3152_run0 : Option (Grid 12) := box27686_30_gram3152_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3152_run0_eq : (box27686_30_gram3148_right.bind (run row27686Orientation.signs 4 0x9174978371838731)) = box27686_30_gram3152_run0 := by decide +kernel

private theorem box27686_30_gram3152_run : box27686_30_gram3148_right.bind (run row27686Orientation.signs 4 0x9174978371838731) = box27686_30_gram3152_run0 :=
  box27686_30_gram3152_run0_eq

def box27686_30_gram3152 : Tree 12 := .close 4 0x9174978371838731
private theorem box27686_30_gram3152_checked : box27686_30_gram3152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3148_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3152_run (by decide +kernel)

def box27686_30_gram3148 : Tree 12 := .split 16 0x98319830b0a881738073914387a1a0814371a071b783718370838173807387a1 3 7 (127392946700546) box27686_30_gram3149 box27686_30_gram3152
private theorem box27686_30_gram3148_checked : box27686_30_gram3148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3146_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3148_run box27686_30_gram3148_left_eq box27686_30_gram3148_right_eq box27686_30_gram3149_checked box27686_30_gram3152_checked

def box27686_30_gram3146 : Tree 12 := .split 1 0x7031 1 10 (52331092921398) box27686_30_gram3147 box27686_30_gram3148
private theorem box27686_30_gram3146_checked : box27686_30_gram3146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3145_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3146_run box27686_30_gram3146_left_eq box27686_30_gram3146_right_eq box27686_30_gram3147_checked box27686_30_gram3148_checked

private def box27686_30_gram3153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3145_right.bind (run row27686Orientation.signs 3 0x81a787a18731))).map Grid.toRows)
private def box27686_30_gram3153_run0 : Option (Grid 12) := box27686_30_gram3153_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3153_run0_eq : (box27686_30_gram3145_right.bind (run row27686Orientation.signs 3 0x81a787a18731)) = box27686_30_gram3153_run0 := by decide +kernel

private theorem box27686_30_gram3153_run : box27686_30_gram3145_right.bind (run row27686Orientation.signs 3 0x81a787a18731) = box27686_30_gram3153_run0 :=
  box27686_30_gram3153_run0_eq

def box27686_30_gram3153 : Tree 12 := .close 3 0x81a787a18731
private theorem box27686_30_gram3153_checked : box27686_30_gram3153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3145_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3153_run (by decide +kernel)

def box27686_30_gram3145 : Tree 12 := .split 1 0x8731 3 7 (139124545699893) box27686_30_gram3146 box27686_30_gram3153
private theorem box27686_30_gram3145_checked : box27686_30_gram3145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3143_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3145_run box27686_30_gram3145_left_eq box27686_30_gram3145_right_eq box27686_30_gram3146_checked box27686_30_gram3153_checked

def box27686_30_gram3143 : Tree 12 := .split 0 0x0 1 7 (-72906672768509) box27686_30_gram3144 box27686_30_gram3145
theorem box27686_30_gram3143_checked : box27686_30_gram3143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3142_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3143_run box27686_30_gram3143_left_eq box27686_30_gram3143_right_eq box27686_30_gram3144_checked box27686_30_gram3145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
