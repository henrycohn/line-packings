module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box07.Bounds

/-! # Gram checks for row 23860 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram0_right.bind (run row23860Orientation.signs 16 0x502121303210215321303210215321303210215321303210a1b4215321303210))).map Grid.toRows)
private def box23860_7_gram30_run0 : Option (Grid 12) := box23860_7_gram30_run0Rows.map Grid.ofRows
private theorem box23860_7_gram30_run0_eq : (box23860_7_gram0_right.bind (run row23860Orientation.signs 16 0x502121303210215321303210215321303210215321303210a1b4215321303210)) = box23860_7_gram30_run0 := by decide +kernel

private theorem box23860_7_gram30_run : box23860_7_gram0_right.bind (run row23860Orientation.signs 16 0x502121303210215321303210215321303210215321303210a1b4215321303210) = box23860_7_gram30_run0 :=
  box23860_7_gram30_run0_eq

private def box23860_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram30_run0 0 0 1 11 (158290810099673) false).map Grid.toRows)
private def box23860_7_gram30_left : Option (Grid 12) := box23860_7_gram30_leftRows.map Grid.ofRows
private theorem box23860_7_gram30_left_eq : splitChild? row23860Orientation.signs box23860_7_gram30_run0 0 0 1 11 (158290810099673) false = box23860_7_gram30_left := by decide +kernel

private def box23860_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram30_run0 0 0 1 11 (158290810099673) true).map Grid.toRows)
private def box23860_7_gram30_right : Option (Grid 12) := box23860_7_gram30_rightRows.map Grid.ofRows
private theorem box23860_7_gram30_right_eq : splitChild? row23860Orientation.signs box23860_7_gram30_run0 0 0 1 11 (158290810099673) true = box23860_7_gram30_right := by decide +kernel

private def box23860_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram30_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_7_gram31_run0 : Option (Grid 12) := box23860_7_gram31_run0Rows.map Grid.ofRows
private theorem box23860_7_gram31_run0_eq : (box23860_7_gram30_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_7_gram31_run0 := by decide +kernel

private theorem box23860_7_gram31_run : box23860_7_gram30_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_7_gram31_run0 :=
  box23860_7_gram31_run0_eq

private def box23860_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram31_run0 0 0 0 5 (163995149921026) false).map Grid.toRows)
private def box23860_7_gram31_left : Option (Grid 12) := box23860_7_gram31_leftRows.map Grid.ofRows
private theorem box23860_7_gram31_left_eq : splitChild? row23860Orientation.signs box23860_7_gram31_run0 0 0 0 5 (163995149921026) false = box23860_7_gram31_left := by decide +kernel

private def box23860_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram31_run0 0 0 0 5 (163995149921026) true).map Grid.toRows)
private def box23860_7_gram31_right : Option (Grid 12) := box23860_7_gram31_rightRows.map Grid.ofRows
private theorem box23860_7_gram31_right_eq : splitChild? row23860Orientation.signs box23860_7_gram31_run0 0 0 0 5 (163995149921026) true = box23860_7_gram31_right := by decide +kernel

private def box23860_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram31_left.bind (run row23860Orientation.signs 32 0x53979587738597a4985397537532956094609540742053104210321074a9738597a49753705395626052753274324251405192314321502164b094605460926042609160215065406140213053104310321061b5738560527532b051405150215460215065405310))).map Grid.toRows)
private def box23860_7_gram32_run0 : Option (Grid 12) := box23860_7_gram32_run0Rows.map Grid.ofRows
private theorem box23860_7_gram32_run0_eq : (box23860_7_gram31_left.bind (run row23860Orientation.signs 32 0x53979587738597a4985397537532956094609540742053104210321074a9738597a49753705395626052753274324251405192314321502164b094605460926042609160215065406140213053104310321061b5738560527532b051405150215460215065405310)) = box23860_7_gram32_run0 := by decide +kernel

private def box23860_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram32_run0.bind (run row23860Orientation.signs 20 0x53979587738597a4985397537532956094609540742053104210321074a9738597a4975370539562))).map Grid.toRows)
private def box23860_7_gram32_run32 : Option (Grid 12) := box23860_7_gram32_run32Rows.map Grid.ofRows
private theorem box23860_7_gram32_run32_eq : (box23860_7_gram32_run0.bind (run row23860Orientation.signs 20 0x53979587738597a4985397537532956094609540742053104210321074a9738597a4975370539562)) = box23860_7_gram32_run32 := by decide +kernel

private theorem box23860_7_gram32_run : box23860_7_gram31_left.bind (run row23860Orientation.signs 52 0x53979587738597a4985397537532956094609540742053104210321074a9738597a49753705395626052753274324251405192314321502164b094605460926042609160215065406140213053104310321061b5738560527532b051405150215460215065405310) = box23860_7_gram32_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x53979587738597a4985397537532956094609540742053104210321074a9738597a49753705395626052753274324251405192314321502164b094605460926042609160215065406140213053104310321061b5738560527532b051405150215460215065405310 box23860_7_gram32_run0_eq (box23860_7_gram32_run32_eq)

def box23860_7_gram32 : Tree 12 := .close 52 0x53979587738597a4985397537532956094609540742053104210321074a9738597a49753705395626052753274324251405192314321502164b094605460926042609160215065406140213053104310321061b5738560527532b051405150215460215065405310
private theorem box23860_7_gram32_checked : box23860_7_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram32_run (by decide +kernel)

private def box23860_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram31_right.bind (run row23860Orientation.signs 4 0x2130321021535310))).map Grid.toRows)
private def box23860_7_gram33_run0 : Option (Grid 12) := box23860_7_gram33_run0Rows.map Grid.ofRows
private theorem box23860_7_gram33_run0_eq : (box23860_7_gram31_right.bind (run row23860Orientation.signs 4 0x2130321021535310)) = box23860_7_gram33_run0 := by decide +kernel

private theorem box23860_7_gram33_run : box23860_7_gram31_right.bind (run row23860Orientation.signs 4 0x2130321021535310) = box23860_7_gram33_run0 :=
  box23860_7_gram33_run0_eq

private def box23860_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram33_run0 0 0 1 11 (134803401766387) false).map Grid.toRows)
private def box23860_7_gram33_left : Option (Grid 12) := box23860_7_gram33_leftRows.map Grid.ofRows
private theorem box23860_7_gram33_left_eq : splitChild? row23860Orientation.signs box23860_7_gram33_run0 0 0 1 11 (134803401766387) false = box23860_7_gram33_left := by decide +kernel

private def box23860_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram33_run0 0 0 1 11 (134803401766387) true).map Grid.toRows)
private def box23860_7_gram33_right : Option (Grid 12) := box23860_7_gram33_rightRows.map Grid.ofRows
private theorem box23860_7_gram33_right_eq : splitChild? row23860Orientation.signs box23860_7_gram33_run0 0 0 1 11 (134803401766387) true = box23860_7_gram33_right := by decide +kernel

private def box23860_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram33_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1))).map Grid.toRows)
private def box23860_7_gram34_run0 : Option (Grid 12) := box23860_7_gram34_run0Rows.map Grid.ofRows
private theorem box23860_7_gram34_run0_eq : (box23860_7_gram33_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1)) = box23860_7_gram34_run0 := by decide +kernel

private theorem box23860_7_gram34_run : box23860_7_gram33_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1) = box23860_7_gram34_run0 :=
  box23860_7_gram34_run0_eq

private def box23860_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram34_run0 0 0 0 5 (184630388343635) false).map Grid.toRows)
private def box23860_7_gram34_left : Option (Grid 12) := box23860_7_gram34_leftRows.map Grid.ofRows
private theorem box23860_7_gram34_left_eq : splitChild? row23860Orientation.signs box23860_7_gram34_run0 0 0 0 5 (184630388343635) false = box23860_7_gram34_left := by decide +kernel

private def box23860_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram34_run0 0 0 0 5 (184630388343635) true).map Grid.toRows)
private def box23860_7_gram34_right : Option (Grid 12) := box23860_7_gram34_rightRows.map Grid.ofRows
private theorem box23860_7_gram34_right_eq : splitChild? row23860Orientation.signs box23860_7_gram34_run0 0 0 0 5 (184630388343635) true = box23860_7_gram34_right := by decide +kernel

private def box23860_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram34_left.bind (run row23860Orientation.signs 32 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b0946092609540654021307420321074a9738597a49753b2532153956260527532b261b32192b0946092604260954065402130742032107385b25321537053956260527532b261b321946042606540213032107385b253215360527532b261b32164b0b96042506540213032107385b25360527532b261b351b251b0514051215065405310))).map Grid.toRows)
private def box23860_7_gram35_run0 : Option (Grid 12) := box23860_7_gram35_run0Rows.map Grid.ofRows
private theorem box23860_7_gram35_run0_eq : (box23860_7_gram34_left.bind (run row23860Orientation.signs 32 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b0946092609540654021307420321074a9738597a49753b2532153956260527532b261b32192b0946092604260954065402130742032107385b25321537053956260527532b261b321946042606540213032107385b253215360527532b261b32164b0b96042506540213032107385b25360527532b261b351b251b0514051215065405310)) = box23860_7_gram35_run0 := by decide +kernel

private def box23860_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram35_run0.bind (run row23860Orientation.signs 32 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b0946092609540654021307420321074a9738597a49753b2532153956260527532b261b32192b0946092604260954065402130742032107385b25321537053956260527532))).map Grid.toRows)
private def box23860_7_gram35_run32 : Option (Grid 12) := box23860_7_gram35_run32Rows.map Grid.ofRows
private theorem box23860_7_gram35_run32_eq : (box23860_7_gram35_run0.bind (run row23860Orientation.signs 32 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b0946092609540654021307420321074a9738597a49753b2532153956260527532b261b32192b0946092604260954065402130742032107385b25321537053956260527532)) = box23860_7_gram35_run32 := by decide +kernel

private def box23860_7_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram35_run32.bind (run row23860Orientation.signs 32 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b094609260))).map Grid.toRows)
private def box23860_7_gram35_run64 : Option (Grid 12) := box23860_7_gram35_run64Rows.map Grid.ofRows
private theorem box23860_7_gram35_run64_eq : (box23860_7_gram35_run32.bind (run row23860Orientation.signs 32 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b094609260)) = box23860_7_gram35_run64 := by decide +kernel

private def box23860_7_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram35_run64.bind (run row23860Orientation.signs 5 0x74a994a797a497539562))).map Grid.toRows)
private def box23860_7_gram35_run96 : Option (Grid 12) := box23860_7_gram35_run96Rows.map Grid.ofRows
private theorem box23860_7_gram35_run96_eq : (box23860_7_gram35_run64.bind (run row23860Orientation.signs 5 0x74a994a797a497539562)) = box23860_7_gram35_run96 := by decide +kernel

private theorem box23860_7_gram35_run : box23860_7_gram34_left.bind (run row23860Orientation.signs 101 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b0946092609540654021307420321074a9738597a49753b2532153956260527532b261b32192b0946092604260954065402130742032107385b25321537053956260527532b261b321946042606540213032107385b253215360527532b261b32164b0b96042506540213032107385b25360527532b261b351b251b0514051215065405310) = box23860_7_gram35_run96 :=
  run_from_eq row23860Orientation.signs 32 69 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b0946092609540654021307420321074a9738597a49753b2532153956260527532b261b32192b0946092604260954065402130742032107385b25321537053956260527532b261b321946042606540213032107385b253215360527532b261b32164b0b96042506540213032107385b25360527532b261b351b251b0514051215065405310 box23860_7_gram35_run0_eq (run_from_eq row23860Orientation.signs 32 37 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b0946092609540654021307420321074a9738597a49753b2532153956260527532b261b32192b0946092604260954065402130742032107385b25321537053956260527532 box23860_7_gram35_run32_eq (run_from_eq row23860Orientation.signs 32 5 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b094609260 box23860_7_gram35_run64_eq (box23860_7_gram35_run96_eq)))

def box23860_7_gram35 : Tree 12 := .close 101 0x74a994a797a497539562753295409240742074a994a7738597a4975395627532703292b0926042609540321074a994a7738597a49753b2532153956260527532b261b32192b0946092609540654021307420321074a9738597a49753b2532153956260527532b261b32192b0946092604260954065402130742032107385b25321537053956260527532b261b321946042606540213032107385b253215360527532b261b32164b0b96042506540213032107385b25360527532b261b351b251b0514051215065405310
private theorem box23860_7_gram35_checked : box23860_7_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram35_run (by decide +kernel)

private def box23860_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram34_right.bind (run row23860Orientation.signs 8 0x32102153321021537032321021505310))).map Grid.toRows)
private def box23860_7_gram36_run0 : Option (Grid 12) := box23860_7_gram36_run0Rows.map Grid.ofRows
private theorem box23860_7_gram36_run0_eq : (box23860_7_gram34_right.bind (run row23860Orientation.signs 8 0x32102153321021537032321021505310)) = box23860_7_gram36_run0 := by decide +kernel

private theorem box23860_7_gram36_run : box23860_7_gram34_right.bind (run row23860Orientation.signs 8 0x32102153321021537032321021505310) = box23860_7_gram36_run0 :=
  box23860_7_gram36_run0_eq

private def box23860_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram36_run0 0 0 1 11 (123059697599744) false).map Grid.toRows)
private def box23860_7_gram36_left : Option (Grid 12) := box23860_7_gram36_leftRows.map Grid.ofRows
private theorem box23860_7_gram36_left_eq : splitChild? row23860Orientation.signs box23860_7_gram36_run0 0 0 1 11 (123059697599744) false = box23860_7_gram36_left := by decide +kernel

private def box23860_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram36_run0 0 0 1 11 (123059697599744) true).map Grid.toRows)
private def box23860_7_gram36_right : Option (Grid 12) := box23860_7_gram36_rightRows.map Grid.ofRows
private theorem box23860_7_gram36_right_eq : splitChild? row23860Orientation.signs box23860_7_gram36_run0 0 0 1 11 (123059697599744) true = box23860_7_gram36_right := by decide +kernel

private def box23860_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram36_left.bind (run row23860Orientation.signs 18 0xba40a0727053a2437385a3947532a04194b07385425343514051a541b960753254b1b051))).map Grid.toRows)
private def box23860_7_gram37_run0 : Option (Grid 12) := box23860_7_gram37_run0Rows.map Grid.ofRows
private theorem box23860_7_gram37_run0_eq : (box23860_7_gram36_left.bind (run row23860Orientation.signs 18 0xba40a0727053a2437385a3947532a04194b07385425343514051a541b960753254b1b051)) = box23860_7_gram37_run0 := by decide +kernel

private theorem box23860_7_gram37_run : box23860_7_gram36_left.bind (run row23860Orientation.signs 18 0xba40a0727053a2437385a3947532a04194b07385425343514051a541b960753254b1b051) = box23860_7_gram37_run0 :=
  box23860_7_gram37_run0_eq

private def box23860_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram37_run0 0 0 0 5 (194948007554940) false).map Grid.toRows)
private def box23860_7_gram37_left : Option (Grid 12) := box23860_7_gram37_leftRows.map Grid.ofRows
private theorem box23860_7_gram37_left_eq : splitChild? row23860Orientation.signs box23860_7_gram37_run0 0 0 0 5 (194948007554940) false = box23860_7_gram37_left := by decide +kernel

private def box23860_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram37_run0 0 0 0 5 (194948007554940) true).map Grid.toRows)
private def box23860_7_gram37_right : Option (Grid 12) := box23860_7_gram37_rightRows.map Grid.ofRows
private theorem box23860_7_gram37_right_eq : splitChild? row23860Orientation.signs box23860_7_gram37_run0 0 0 0 5 (194948007554940) true = box23860_7_gram37_right := by decide +kernel

private def box23860_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram37_left.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a5b4753294b0ba90b960ba407385a853a543a072605275327032b3514351b05132505310))).map Grid.toRows)
private def box23860_7_gram38_run0 : Option (Grid 12) := box23860_7_gram38_run0Rows.map Grid.ofRows
private theorem box23860_7_gram38_run0_eq : (box23860_7_gram37_left.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a5b4753294b0ba90b960ba407385a853a543a072605275327032b3514351b05132505310)) = box23860_7_gram38_run0 := by decide +kernel

private theorem box23860_7_gram38_run : box23860_7_gram37_left.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a5b4753294b0ba90b960ba407385a853a543a072605275327032b3514351b05132505310) = box23860_7_gram38_run0 :=
  box23860_7_gram38_run0_eq

def box23860_7_gram38 : Tree 12 := .close 21 0x43a9a3b8a875a5b4753294b0ba90b960ba407385a853a543a072605275327032b3514351b05132505310
private theorem box23860_7_gram38_checked : box23860_7_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram38_run (by decide +kernel)

private def box23860_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram37_right.bind (run row23860Orientation.signs 20 0x327573a475a374a37453a543a5323210a3b97385a375a3942153a5437532b3514351325021505310))).map Grid.toRows)
private def box23860_7_gram39_run0 : Option (Grid 12) := box23860_7_gram39_run0Rows.map Grid.ofRows
private theorem box23860_7_gram39_run0_eq : (box23860_7_gram37_right.bind (run row23860Orientation.signs 20 0x327573a475a374a37453a543a5323210a3b97385a375a3942153a5437532b3514351325021505310)) = box23860_7_gram39_run0 := by decide +kernel

private theorem box23860_7_gram39_run : box23860_7_gram37_right.bind (run row23860Orientation.signs 20 0x327573a475a374a37453a543a5323210a3b97385a375a3942153a5437532b3514351325021505310) = box23860_7_gram39_run0 :=
  box23860_7_gram39_run0_eq

def box23860_7_gram39 : Tree 12 := .close 20 0x327573a475a374a37453a543a5323210a3b97385a375a3942153a5437532b3514351325021505310
private theorem box23860_7_gram39_checked : box23860_7_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram39_run (by decide +kernel)

def box23860_7_gram37 : Tree 12 := .split 18 0xba40a0727053a2437385a3947532a04194b07385425343514051a541b960753254b1b051 0 5 (194948007554940) box23860_7_gram38 box23860_7_gram39
private theorem box23860_7_gram37_checked : box23860_7_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box23860_7_gram37_run box23860_7_gram37_left_eq box23860_7_gram37_right_eq box23860_7_gram38_checked box23860_7_gram39_checked

private def box23860_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram36_right.bind (run row23860Orientation.signs 32 0x75a3a543a372a532a340a2403210a3b9a0b942a721b57385a5b490a4a0727532b261ba40321021b57385a243a0727532b261321042a721b57385a394745342532153a24375327032b261a04194b0321021b57385a394425321537532b26142614351405194b061b0b960321061b521b57385753254b1b261b351b051))).map Grid.toRows)
private def box23860_7_gram40_run0 : Option (Grid 12) := box23860_7_gram40_run0Rows.map Grid.ofRows
private theorem box23860_7_gram40_run0_eq : (box23860_7_gram36_right.bind (run row23860Orientation.signs 32 0x75a3a543a372a532a340a2403210a3b9a0b942a721b57385a5b490a4a0727532b261ba40321021b57385a243a0727532b261321042a721b57385a394745342532153a24375327032b261a04194b0321021b57385a394425321537532b26142614351405194b061b0b960321061b521b57385753254b1b261b351b051)) = box23860_7_gram40_run0 := by decide +kernel

private def box23860_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram40_run0.bind (run row23860Orientation.signs 30 0x75a3a543a372a532a340a2403210a3b9a0b942a721b57385a5b490a4a0727532b261ba40321021b57385a243a0727532b261321042a721b57385a394))).map Grid.toRows)
private def box23860_7_gram40_run32 : Option (Grid 12) := box23860_7_gram40_run32Rows.map Grid.ofRows
private theorem box23860_7_gram40_run32_eq : (box23860_7_gram40_run0.bind (run row23860Orientation.signs 30 0x75a3a543a372a532a340a2403210a3b9a0b942a721b57385a5b490a4a0727532b261ba40321021b57385a243a0727532b261321042a721b57385a394)) = box23860_7_gram40_run32 := by decide +kernel

private theorem box23860_7_gram40_run : box23860_7_gram36_right.bind (run row23860Orientation.signs 62 0x75a3a543a372a532a340a2403210a3b9a0b942a721b57385a5b490a4a0727532b261ba40321021b57385a243a0727532b261321042a721b57385a394745342532153a24375327032b261a04194b0321021b57385a394425321537532b26142614351405194b061b0b960321061b521b57385753254b1b261b351b051) = box23860_7_gram40_run32 :=
  run_from_eq row23860Orientation.signs 32 30 0x75a3a543a372a532a340a2403210a3b9a0b942a721b57385a5b490a4a0727532b261ba40321021b57385a243a0727532b261321042a721b57385a394745342532153a24375327032b261a04194b0321021b57385a394425321537532b26142614351405194b061b0b960321061b521b57385753254b1b261b351b051 box23860_7_gram40_run0_eq (box23860_7_gram40_run32_eq)

def box23860_7_gram40 : Tree 12 := .close 62 0x75a3a543a372a532a340a2403210a3b9a0b942a721b57385a5b490a4a0727532b261ba40321021b57385a243a0727532b261321042a721b57385a394745342532153a24375327032b261a04194b0321021b57385a394425321537532b26142614351405194b061b0b960321061b521b57385753254b1b261b351b051
private theorem box23860_7_gram40_checked : box23860_7_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram40_run (by decide +kernel)

def box23860_7_gram36 : Tree 12 := .split 8 0x32102153321021537032321021505310 1 11 (123059697599744) box23860_7_gram37 box23860_7_gram40
private theorem box23860_7_gram36_checked : box23860_7_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram36_run box23860_7_gram36_left_eq box23860_7_gram36_right_eq box23860_7_gram37_checked box23860_7_gram40_checked

def box23860_7_gram34 : Tree 12 := .split 5 0x61b542514051654054b1 0 5 (184630388343635) box23860_7_gram35 box23860_7_gram36
private theorem box23860_7_gram34_checked : box23860_7_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box23860_7_gram34_run box23860_7_gram34_left_eq box23860_7_gram34_right_eq box23860_7_gram35_checked box23860_7_gram36_checked

private def box23860_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram33_right.bind (run row23860Orientation.signs 32 0x61b521b5215365b26052b261321061b521b5b253215365b2b261b321321021b5b253b261b321321061b521b5215365b2b261321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b521b52153b2616540321061b521b565b2b261405143b061b5b25365b254b1b351b251b051))).map Grid.toRows)
private def box23860_7_gram41_run0 : Option (Grid 12) := box23860_7_gram41_run0Rows.map Grid.ofRows
private theorem box23860_7_gram41_run0_eq : (box23860_7_gram33_right.bind (run row23860Orientation.signs 32 0x61b521b5215365b26052b261321061b521b5b253215365b2b261b321321021b5b253b261b321321061b521b5215365b2b261321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b521b52153b2616540321061b521b565b2b261405143b061b5b25365b254b1b351b251b051)) = box23860_7_gram41_run0 := by decide +kernel

private def box23860_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram41_run0.bind (run row23860Orientation.signs 29 0x61b521b5215365b26052b261321061b521b5b253215365b2b261b321321021b5b253b261b321321061b521b5215365b2b261321061b521b5b253))).map Grid.toRows)
private def box23860_7_gram41_run32 : Option (Grid 12) := box23860_7_gram41_run32Rows.map Grid.ofRows
private theorem box23860_7_gram41_run32_eq : (box23860_7_gram41_run0.bind (run row23860Orientation.signs 29 0x61b521b5215365b26052b261321061b521b5b253215365b2b261b321321021b5b253b261b321321061b521b5215365b2b261321061b521b5b253)) = box23860_7_gram41_run32 := by decide +kernel

private theorem box23860_7_gram41_run : box23860_7_gram33_right.bind (run row23860Orientation.signs 61 0x61b521b5215365b26052b261321061b521b5b253215365b2b261b321321021b5b253b261b321321061b521b5215365b2b261321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b521b52153b2616540321061b521b565b2b261405143b061b5b25365b254b1b351b251b051) = box23860_7_gram41_run32 :=
  run_from_eq row23860Orientation.signs 32 29 0x61b521b5215365b26052b261321061b521b5b253215365b2b261b321321021b5b253b261b321321061b521b5215365b2b261321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b521b52153b2616540321061b521b565b2b261405143b061b5b25365b254b1b351b251b051 box23860_7_gram41_run0_eq (box23860_7_gram41_run32_eq)

private def box23860_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram41_run32 0 0 0 5 (184630388343635) false).map Grid.toRows)
private def box23860_7_gram41_left : Option (Grid 12) := box23860_7_gram41_leftRows.map Grid.ofRows
private theorem box23860_7_gram41_left_eq : splitChild? row23860Orientation.signs box23860_7_gram41_run32 0 0 0 5 (184630388343635) false = box23860_7_gram41_left := by decide +kernel

private def box23860_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram41_run32 0 0 0 5 (184630388343635) true).map Grid.toRows)
private def box23860_7_gram41_right : Option (Grid 12) := box23860_7_gram41_rightRows.map Grid.ofRows
private theorem box23860_7_gram41_right_eq : splitChild? row23860Orientation.signs box23860_7_gram41_run32 0 0 0 5 (184630388343635) true = box23860_7_gram41_right := by decide +kernel

private def box23860_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram41_left.bind (run row23860Orientation.signs 24 0xb15353b2b352b261b32121b0b1606120321021b5b2532153b3526052b261b061b351b251b05161b02150654053103210))).map Grid.toRows)
private def box23860_7_gram42_run0 : Option (Grid 12) := box23860_7_gram42_run0Rows.map Grid.ofRows
private theorem box23860_7_gram42_run0_eq : (box23860_7_gram41_left.bind (run row23860Orientation.signs 24 0xb15353b2b352b261b32121b0b1606120321021b5b2532153b3526052b261b061b351b251b05161b02150654053103210)) = box23860_7_gram42_run0 := by decide +kernel

private theorem box23860_7_gram42_run : box23860_7_gram41_left.bind (run row23860Orientation.signs 24 0xb15353b2b352b261b32121b0b1606120321021b5b2532153b3526052b261b061b351b251b05161b02150654053103210) = box23860_7_gram42_run0 :=
  box23860_7_gram42_run0_eq

def box23860_7_gram42 : Tree 12 := .close 24 0xb15353b2b352b261b32121b0b1606120321021b5b2532153b3526052b261b061b351b251b05161b02150654053103210
private theorem box23860_7_gram42_checked : box23860_7_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram42_run (by decide +kernel)

private def box23860_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram41_right.bind (run row23860Orientation.signs 32 0x61b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5215365b2b261321061b521b5b253215365b2b352b261321061b521b565b2b261b2532153b351405153103210))).map Grid.toRows)
private def box23860_7_gram43_run0 : Option (Grid 12) := box23860_7_gram43_run0Rows.map Grid.ofRows
private theorem box23860_7_gram43_run0_eq : (box23860_7_gram41_right.bind (run row23860Orientation.signs 32 0x61b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5215365b2b261321061b521b5b253215365b2b352b261321061b521b565b2b261b2532153b351405153103210)) = box23860_7_gram43_run0 := by decide +kernel

private def box23860_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram43_run0.bind (run row23860Orientation.signs 32 0x61b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b2613210))).map Grid.toRows)
private def box23860_7_gram43_run32 : Option (Grid 12) := box23860_7_gram43_run32Rows.map Grid.ofRows
private theorem box23860_7_gram43_run32_eq : (box23860_7_gram43_run0.bind (run row23860Orientation.signs 32 0x61b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b2613210)) = box23860_7_gram43_run32 := by decide +kernel

private theorem box23860_7_gram43_run : box23860_7_gram41_right.bind (run row23860Orientation.signs 64 0x61b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5215365b2b261321061b521b5b253215365b2b352b261321061b521b565b2b261b2532153b351405153103210) = box23860_7_gram43_run32 :=
  run_from_eq row23860Orientation.signs 32 32 0x61b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5215365b2b261321061b521b5b253215365b2b352b261321061b521b565b2b261b2532153b351405153103210 box23860_7_gram43_run0_eq (box23860_7_gram43_run32_eq)

private def box23860_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram43_run32 0 0 1 11 (146547105933030) false).map Grid.toRows)
private def box23860_7_gram43_left : Option (Grid 12) := box23860_7_gram43_leftRows.map Grid.ofRows
private theorem box23860_7_gram43_left_eq : splitChild? row23860Orientation.signs box23860_7_gram43_run32 0 0 1 11 (146547105933030) false = box23860_7_gram43_left := by decide +kernel

private def box23860_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram43_run32 0 0 1 11 (146547105933030) true).map Grid.toRows)
private def box23860_7_gram43_right : Option (Grid 12) := box23860_7_gram43_rightRows.map Grid.ofRows
private theorem box23860_7_gram43_right_eq : splitChild? row23860Orientation.signs box23860_7_gram43_run32 0 0 1 11 (146547105933030) true = box23860_7_gram43_right := by decide +kernel

private def box23860_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram43_left.bind (run row23860Orientation.signs 32 0xb1a4ba93a1939162b352a342b2614231b321432192b061b021b04260321021b5a394b2532153a243a372b3526052b261435142514051432194b091b0b9604260321061b521b57385b253215365b2605254b1b261b351b051b3213210))).map Grid.toRows)
private def box23860_7_gram44_run0 : Option (Grid 12) := box23860_7_gram44_run0Rows.map Grid.ofRows
private theorem box23860_7_gram44_run0_eq : (box23860_7_gram43_left.bind (run row23860Orientation.signs 32 0xb1a4ba93a1939162b352a342b2614231b321432192b061b021b04260321021b5a394b2532153a243a372b3526052b261435142514051432194b091b0b9604260321061b521b57385b253215365b2605254b1b261b351b051b3213210)) = box23860_7_gram44_run0 := by decide +kernel

private def box23860_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram44_run0.bind (run row23860Orientation.signs 14 0xb1a4ba93a1939162b352a342b2614231b321432192b061b021b04260))).map Grid.toRows)
private def box23860_7_gram44_run32 : Option (Grid 12) := box23860_7_gram44_run32Rows.map Grid.ofRows
private theorem box23860_7_gram44_run32_eq : (box23860_7_gram44_run0.bind (run row23860Orientation.signs 14 0xb1a4ba93a1939162b352a342b2614231b321432192b061b021b04260)) = box23860_7_gram44_run32 := by decide +kernel

private theorem box23860_7_gram44_run : box23860_7_gram43_left.bind (run row23860Orientation.signs 46 0xb1a4ba93a1939162b352a342b2614231b321432192b061b021b04260321021b5a394b2532153a243a372b3526052b261435142514051432194b091b0b9604260321061b521b57385b253215365b2605254b1b261b351b051b3213210) = box23860_7_gram44_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0xb1a4ba93a1939162b352a342b2614231b321432192b061b021b04260321021b5a394b2532153a243a372b3526052b261435142514051432194b091b0b9604260321061b521b57385b253215365b2605254b1b261b351b051b3213210 box23860_7_gram44_run0_eq (box23860_7_gram44_run32_eq)

def box23860_7_gram44 : Tree 12 := .close 46 0xb1a4ba93a1939162b352a342b2614231b321432192b061b021b04260321021b5a394b2532153a243a372b3526052b261435142514051432194b091b0b9604260321061b521b57385b253215365b2605254b1b261b351b051b3213210
private theorem box23860_7_gram44_checked : box23860_7_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram44_run (by decide +kernel)

private def box23860_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram43_right.bind (run row23860Orientation.signs 10 0xb532b261b35132515321612021b5b253b261b351))).map Grid.toRows)
private def box23860_7_gram45_run0 : Option (Grid 12) := box23860_7_gram45_run0Rows.map Grid.ofRows
private theorem box23860_7_gram45_run0_eq : (box23860_7_gram43_right.bind (run row23860Orientation.signs 10 0xb532b261b35132515321612021b5b253b261b351)) = box23860_7_gram45_run0 := by decide +kernel

private theorem box23860_7_gram45_run : box23860_7_gram43_right.bind (run row23860Orientation.signs 10 0xb532b261b35132515321612021b5b253b261b351) = box23860_7_gram45_run0 :=
  box23860_7_gram45_run0_eq

def box23860_7_gram45 : Tree 12 := .close 10 0xb532b261b35132515321612021b5b253b261b351
private theorem box23860_7_gram45_checked : box23860_7_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram45_run (by decide +kernel)

def box23860_7_gram43 : Tree 12 := .split 64 0x61b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5b253215365b2b352b261321061b521b5215365b2b261321061b521b5b253215365b2b352b261321061b521b565b2b261b2532153b351405153103210 1 11 (146547105933030) box23860_7_gram44 box23860_7_gram45
private theorem box23860_7_gram43_checked : box23860_7_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram43_run box23860_7_gram43_left_eq box23860_7_gram43_right_eq box23860_7_gram44_checked box23860_7_gram45_checked

def box23860_7_gram41 : Tree 12 := .split 61 0x61b521b5215365b26052b261321061b521b5b253215365b2b261b321321021b5b253b261b321321061b521b5215365b2b261321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b521b52153b2616540321061b521b565b2b261405143b061b5b25365b254b1b351b251b051 0 5 (184630388343635) box23860_7_gram42 box23860_7_gram43
private theorem box23860_7_gram41_checked : box23860_7_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram41_run box23860_7_gram41_left_eq box23860_7_gram41_right_eq box23860_7_gram42_checked box23860_7_gram43_checked

def box23860_7_gram33 : Tree 12 := .split 4 0x2130321021535310 1 11 (134803401766387) box23860_7_gram34 box23860_7_gram41
private theorem box23860_7_gram33_checked : box23860_7_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram33_run box23860_7_gram33_left_eq box23860_7_gram33_right_eq box23860_7_gram34_checked box23860_7_gram41_checked

def box23860_7_gram31 : Tree 12 := .split 1 0x54b1 0 5 (163995149921026) box23860_7_gram32 box23860_7_gram33
private theorem box23860_7_gram31_checked : box23860_7_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box23860_7_gram31_run box23860_7_gram31_left_eq box23860_7_gram31_right_eq box23860_7_gram32_checked box23860_7_gram33_checked

private def box23860_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram30_right.bind (run row23860Orientation.signs 21 0xb62161b021b0b1206120b21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_7_gram46_run0 : Option (Grid 12) := box23860_7_gram46_run0Rows.map Grid.ofRows
private theorem box23860_7_gram46_run0_eq : (box23860_7_gram30_right.bind (run row23860Orientation.signs 21 0xb62161b021b0b1206120b21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051)) = box23860_7_gram46_run0 := by decide +kernel

private theorem box23860_7_gram46_run : box23860_7_gram30_right.bind (run row23860Orientation.signs 21 0xb62161b021b0b1206120b21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051) = box23860_7_gram46_run0 :=
  box23860_7_gram46_run0_eq

def box23860_7_gram46 : Tree 12 := .close 21 0xb62161b021b0b1206120b21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051
private theorem box23860_7_gram46_checked : box23860_7_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram46_run (by decide +kernel)

def box23860_7_gram30 : Tree 12 := .split 16 0x502121303210215321303210215321303210215321303210a1b4215321303210 1 11 (158290810099673) box23860_7_gram31 box23860_7_gram46
theorem box23860_7_gram30_checked : box23860_7_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram30_run box23860_7_gram30_left_eq box23860_7_gram30_right_eq box23860_7_gram31_checked box23860_7_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
