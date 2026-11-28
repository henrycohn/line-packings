module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box07.Bounds

/-! # Gram checks for row 27136 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram29_left.bind (run row27136Orientation.signs 5 0xb0a3a1947194a094a974))).map Grid.toRows)
private def box27136_7_gram30_run0 : Option (Grid 12) := box27136_7_gram30_run0Rows.map Grid.ofRows
private theorem box27136_7_gram30_run0_eq : (box27136_7_gram29_left.bind (run row27136Orientation.signs 5 0xb0a3a1947194a094a974)) = box27136_7_gram30_run0 := by decide +kernel

private theorem box27136_7_gram30_run : box27136_7_gram29_left.bind (run row27136Orientation.signs 5 0xb0a3a1947194a094a974) = box27136_7_gram30_run0 :=
  box27136_7_gram30_run0_eq

private def box27136_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram30_run0 0 0 3 7 (138790687257739) false).map Grid.toRows)
private def box27136_7_gram30_left : Option (Grid 12) := box27136_7_gram30_leftRows.map Grid.ofRows
private theorem box27136_7_gram30_left_eq : splitChild? row27136Orientation.signs box27136_7_gram30_run0 0 0 3 7 (138790687257739) false = box27136_7_gram30_left := by decide +kernel

private def box27136_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram30_run0 0 0 3 7 (138790687257739) true).map Grid.toRows)
private def box27136_7_gram30_right : Option (Grid 12) := box27136_7_gram30_rightRows.map Grid.ofRows
private theorem box27136_7_gram30_right_eq : splitChild? row27136Orientation.signs box27136_7_gram30_run0 0 0 3 7 (138790687257739) true = box27136_7_gram30_right := by decide +kernel

private def box27136_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram30_left.bind (run row27136Orientation.signs 2 0x82738473))).map Grid.toRows)
private def box27136_7_gram31_run0 : Option (Grid 12) := box27136_7_gram31_run0Rows.map Grid.ofRows
private theorem box27136_7_gram31_run0_eq : (box27136_7_gram30_left.bind (run row27136Orientation.signs 2 0x82738473)) = box27136_7_gram31_run0 := by decide +kernel

private theorem box27136_7_gram31_run : box27136_7_gram30_left.bind (run row27136Orientation.signs 2 0x82738473) = box27136_7_gram31_run0 :=
  box27136_7_gram31_run0_eq

private def box27136_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram31_run0 0 0 4 7 (-55420805163371) false).map Grid.toRows)
private def box27136_7_gram31_left : Option (Grid 12) := box27136_7_gram31_leftRows.map Grid.ofRows
private theorem box27136_7_gram31_left_eq : splitChild? row27136Orientation.signs box27136_7_gram31_run0 0 0 4 7 (-55420805163371) false = box27136_7_gram31_left := by decide +kernel

private def box27136_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram31_run0 0 0 4 7 (-55420805163371) true).map Grid.toRows)
private def box27136_7_gram31_right : Option (Grid 12) := box27136_7_gram31_rightRows.map Grid.ofRows
private theorem box27136_7_gram31_right_eq : splitChild? row27136Orientation.signs box27136_7_gram31_run0 0 0 4 7 (-55420805163371) true = box27136_7_gram31_right := by decide +kernel

private def box27136_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram31_left.bind (run row27136Orientation.signs 10 0xb9a39043a041a174704193ba71a4a1947194a974))).map Grid.toRows)
private def box27136_7_gram32_run0 : Option (Grid 12) := box27136_7_gram32_run0Rows.map Grid.ofRows
private theorem box27136_7_gram32_run0_eq : (box27136_7_gram31_left.bind (run row27136Orientation.signs 10 0xb9a39043a041a174704193ba71a4a1947194a974)) = box27136_7_gram32_run0 := by decide +kernel

private theorem box27136_7_gram32_run : box27136_7_gram31_left.bind (run row27136Orientation.signs 10 0xb9a39043a041a174704193ba71a4a1947194a974) = box27136_7_gram32_run0 :=
  box27136_7_gram32_run0_eq

private def box27136_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram32_run0 0 0 3 7 (127465240068366) false).map Grid.toRows)
private def box27136_7_gram32_left : Option (Grid 12) := box27136_7_gram32_leftRows.map Grid.ofRows
private theorem box27136_7_gram32_left_eq : splitChild? row27136Orientation.signs box27136_7_gram32_run0 0 0 3 7 (127465240068366) false = box27136_7_gram32_left := by decide +kernel

private def box27136_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram32_run0 0 0 3 7 (127465240068366) true).map Grid.toRows)
private def box27136_7_gram32_right : Option (Grid 12) := box27136_7_gram32_rightRows.map Grid.ofRows
private theorem box27136_7_gram32_right_eq : splitChild? row27136Orientation.signs box27136_7_gram32_run0 0 0 3 7 (127465240068366) true = box27136_7_gram32_right := by decide +kernel

private def box27136_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram32_left.bind (run row27136Orientation.signs 22 0xb7a4ba74b7a3b4a3b471ba51b7a0a340a140b0a9b398b198b1a570a49374a174a0749074b783817371437043))).map Grid.toRows)
private def box27136_7_gram33_run0 : Option (Grid 12) := box27136_7_gram33_run0Rows.map Grid.ofRows
private theorem box27136_7_gram33_run0_eq : (box27136_7_gram32_left.bind (run row27136Orientation.signs 22 0xb7a4ba74b7a3b4a3b471ba51b7a0a340a140b0a9b398b198b1a570a49374a174a0749074b783817371437043)) = box27136_7_gram33_run0 := by decide +kernel

private theorem box27136_7_gram33_run : box27136_7_gram32_left.bind (run row27136Orientation.signs 22 0xb7a4ba74b7a3b4a3b471ba51b7a0a340a140b0a9b398b198b1a570a49374a174a0749074b783817371437043) = box27136_7_gram33_run0 :=
  box27136_7_gram33_run0_eq

def box27136_7_gram33 : Tree 12 := .close 22 0xb7a4ba74b7a3b4a3b471ba51b7a0a340a140b0a9b398b198b1a570a49374a174a0749074b783817371437043
private theorem box27136_7_gram33_checked : box27136_7_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram33_run (by decide +kernel)

private def box27136_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram32_right.bind (run row27136Orientation.signs 20 0xa672a2b382733210b29692712180b9a3b0738043827121807140b4989374b7838473827380737043))).map Grid.toRows)
private def box27136_7_gram34_run0 : Option (Grid 12) := box27136_7_gram34_run0Rows.map Grid.ofRows
private theorem box27136_7_gram34_run0_eq : (box27136_7_gram32_right.bind (run row27136Orientation.signs 20 0xa672a2b382733210b29692712180b9a3b0738043827121807140b4989374b7838473827380737043)) = box27136_7_gram34_run0 := by decide +kernel

private theorem box27136_7_gram34_run : box27136_7_gram32_right.bind (run row27136Orientation.signs 20 0xa672a2b382733210b29692712180b9a3b0738043827121807140b4989374b7838473827380737043) = box27136_7_gram34_run0 :=
  box27136_7_gram34_run0_eq

private def box27136_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram34_run0 0 0 4 7 (-61133172445136) false).map Grid.toRows)
private def box27136_7_gram34_left : Option (Grid 12) := box27136_7_gram34_leftRows.map Grid.ofRows
private theorem box27136_7_gram34_left_eq : splitChild? row27136Orientation.signs box27136_7_gram34_run0 0 0 4 7 (-61133172445136) false = box27136_7_gram34_left := by decide +kernel

private def box27136_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram34_run0 0 0 4 7 (-61133172445136) true).map Grid.toRows)
private def box27136_7_gram34_right : Option (Grid 12) := box27136_7_gram34_rightRows.map Grid.ofRows
private theorem box27136_7_gram34_right_eq : splitChild? row27136Orientation.signs box27136_7_gram34_run0 0 0 4 7 (-61133172445136) true = box27136_7_gram34_right := by decide +kernel

private def box27136_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram34_left.bind (run row27136Orientation.signs 32 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a742a7a6976497b2969276a274a6b3a2b376926472906242312190324063a992a742a7b2969276a274a6b3a2b360b2324063a9b0a992a742a7a697b296a2b3b9a37692a6729781927142312190b29692766394a9749174a2b3b9a376926072978192712190327071406497927671a4a97493749174a07490747043769292717140))).map Grid.toRows)
private def box27136_7_gram35_run0 : Option (Grid 12) := box27136_7_gram35_run0Rows.map Grid.ofRows
private theorem box27136_7_gram35_run0_eq : (box27136_7_gram34_left.bind (run row27136Orientation.signs 32 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a742a7a6976497b2969276a274a6b3a2b376926472906242312190324063a992a742a7b2969276a274a6b3a2b360b2324063a9b0a992a742a7a697b296a2b3b9a37692a6729781927142312190b29692766394a9749174a2b3b9a376926072978192712190327071406497927671a4a97493749174a07490747043769292717140)) = box27136_7_gram35_run0 := by decide +kernel

private def box27136_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram35_run0.bind (run row27136Orientation.signs 32 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a742a7a6976497b2969276a274a6b3a2b376926472906242312190324063a992a742a7b2969276a274a6b3a2b360b2324063a9b0a992a742a7a697b296a2b3b9a3))).map Grid.toRows)
private def box27136_7_gram35_run32 : Option (Grid 12) := box27136_7_gram35_run32Rows.map Grid.ofRows
private theorem box27136_7_gram35_run32_eq : (box27136_7_gram35_run0.bind (run row27136Orientation.signs 32 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a742a7a6976497b2969276a274a6b3a2b376926472906242312190324063a992a742a7b2969276a274a6b3a2b360b2324063a9b0a992a742a7a697b296a2b3b9a3)) = box27136_7_gram35_run32 := by decide +kernel

private def box27136_7_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram35_run32.bind (run row27136Orientation.signs 17 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a7))).map Grid.toRows)
private def box27136_7_gram35_run64 : Option (Grid 12) := box27136_7_gram35_run64Rows.map Grid.ofRows
private theorem box27136_7_gram35_run64_eq : (box27136_7_gram35_run32.bind (run row27136Orientation.signs 17 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a7)) = box27136_7_gram35_run64 := by decide +kernel

private theorem box27136_7_gram35_run : box27136_7_gram34_left.bind (run row27136Orientation.signs 81 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a742a7a6976497b2969276a274a6b3a2b376926472906242312190324063a992a742a7b2969276a274a6b3a2b360b2324063a9b0a992a742a7a697b296a2b3b9a37692a6729781927142312190b29692766394a9749174a2b3b9a376926072978192712190327071406497927671a4a97493749174a07490747043769292717140) = box27136_7_gram35_run64 :=
  run_from_eq row27136Orientation.signs 32 49 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a742a7a6976497b2969276a274a6b3a2b376926472906242312190324063a992a742a7b2969276a274a6b3a2b360b2324063a9b0a992a742a7a697b296a2b3b9a37692a6729781927142312190b29692766394a9749174a2b3b9a376926072978192712190327071406497927671a4a97493749174a07490747043769292717140 box27136_7_gram35_run0_eq (run_from_eq row27136Orientation.signs 32 17 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a742a7a6976497b2969276a274a6b3a2b376926472906242312190324063a992a742a7b2969276a274a6b3a2b360b2324063a9b0a992a742a7a697b296a2b3b9a3 box27136_7_gram35_run32_eq (box27136_7_gram35_run64_eq))

def box27136_7_gram35 : Tree 12 := .close 81 0x976292ba76a9b2a992a7a697b296a274a6b37642423163a02190632032ba63a992a742a7a6976497b2969276a274a6b3a2b376926472906242312190324063a992a742a7b2969276a274a6b3a2b360b2324063a9b0a992a742a7a697b296a2b3b9a37692a6729781927142312190b29692766394a9749174a2b3b9a376926072978192712190327071406497927671a4a97493749174a07490747043769292717140
private theorem box27136_7_gram35_checked : box27136_7_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram35_run (by decide +kernel)

private def box27136_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram34_right.bind (run row27136Orientation.signs 32 0x70b4b7a470a4a094ba74a9b2ba92b492b962906242714231b721b4a0b740213092ba32bab2a9b0a960a9a697a2974297b2969276a9749074a2b3b9a3b073ba5376926072b781978192818271b4a021803270a34090bab0a9b198b2969276b1a571a470a4a974a1749174a0748173807371437043769292717140))).map Grid.toRows)
private def box27136_7_gram36_run0 : Option (Grid 12) := box27136_7_gram36_run0Rows.map Grid.ofRows
private theorem box27136_7_gram36_run0_eq : (box27136_7_gram34_right.bind (run row27136Orientation.signs 32 0x70b4b7a470a4a094ba74a9b2ba92b492b962906242714231b721b4a0b740213092ba32bab2a9b0a960a9a697a2974297b2969276a9749074a2b3b9a3b073ba5376926072b781978192818271b4a021803270a34090bab0a9b198b2969276b1a571a470a4a974a1749174a0748173807371437043769292717140)) = box27136_7_gram36_run0 := by decide +kernel

private def box27136_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram36_run0.bind (run row27136Orientation.signs 29 0x70b4b7a470a4a094ba74a9b2ba92b492b962906242714231b721b4a0b740213092ba32bab2a9b0a960a9a697a2974297b2969276a9749074a2b3))).map Grid.toRows)
private def box27136_7_gram36_run32 : Option (Grid 12) := box27136_7_gram36_run32Rows.map Grid.ofRows
private theorem box27136_7_gram36_run32_eq : (box27136_7_gram36_run0.bind (run row27136Orientation.signs 29 0x70b4b7a470a4a094ba74a9b2ba92b492b962906242714231b721b4a0b740213092ba32bab2a9b0a960a9a697a2974297b2969276a9749074a2b3)) = box27136_7_gram36_run32 := by decide +kernel

private theorem box27136_7_gram36_run : box27136_7_gram34_right.bind (run row27136Orientation.signs 61 0x70b4b7a470a4a094ba74a9b2ba92b492b962906242714231b721b4a0b740213092ba32bab2a9b0a960a9a697a2974297b2969276a9749074a2b3b9a3b073ba5376926072b781978192818271b4a021803270a34090bab0a9b198b2969276b1a571a470a4a974a1749174a0748173807371437043769292717140) = box27136_7_gram36_run32 :=
  run_from_eq row27136Orientation.signs 32 29 0x70b4b7a470a4a094ba74a9b2ba92b492b962906242714231b721b4a0b740213092ba32bab2a9b0a960a9a697a2974297b2969276a9749074a2b3b9a3b073ba5376926072b781978192818271b4a021803270a34090bab0a9b198b2969276b1a571a470a4a974a1749174a0748173807371437043769292717140 box27136_7_gram36_run0_eq (box27136_7_gram36_run32_eq)

def box27136_7_gram36 : Tree 12 := .close 61 0x70b4b7a470a4a094ba74a9b2ba92b492b962906242714231b721b4a0b740213092ba32bab2a9b0a960a9a697a2974297b2969276a9749074a2b3b9a3b073ba5376926072b781978192818271b4a021803270a34090bab0a9b198b2969276b1a571a470a4a974a1749174a0748173807371437043769292717140
private theorem box27136_7_gram36_checked : box27136_7_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box27136_7_gram36_run (by decide +kernel)

def box27136_7_gram34 : Tree 12 := .split 20 0xa672a2b382733210b29692712180b9a3b0738043827121807140b4989374b7838473827380737043 4 7 (-61133172445136) box27136_7_gram35 box27136_7_gram36
private theorem box27136_7_gram34_checked : box27136_7_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram34_run box27136_7_gram34_left_eq box27136_7_gram34_right_eq box27136_7_gram35_checked box27136_7_gram36_checked

def box27136_7_gram32 : Tree 12 := .split 10 0xb9a39043a041a174704193ba71a4a1947194a974 3 7 (127465240068366) box27136_7_gram33 box27136_7_gram34
private theorem box27136_7_gram32_checked : box27136_7_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box27136_7_gram32_run box27136_7_gram32_left_eq box27136_7_gram32_right_eq box27136_7_gram33_checked box27136_7_gram34_checked

private def box27136_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram31_right.bind (run row27136Orientation.signs 32 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940a3409340b210321090bab0a9b398b296b1a5a97493749174a074907454b3ba53b4538143b04390438043b4a154a1978192718271a341a041218093bab498b398b198b1a5a9749374a1749174b9a38473ba538143978184718271218093bab398a197a97493749174b9a371439781827121807140713093ba71a4a97480737043))).map Grid.toRows)
private def box27136_7_gram37_run0 : Option (Grid 12) := box27136_7_gram37_run0Rows.map Grid.ofRows
private theorem box27136_7_gram37_run0_eq : (box27136_7_gram31_right.bind (run row27136Orientation.signs 32 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940a3409340b210321090bab0a9b398b296b1a5a97493749174a074907454b3ba53b4538143b04390438043b4a154a1978192718271a341a041218093bab498b398b198b1a5a9749374a1749174b9a38473ba538143978184718271218093bab398a197a97493749174b9a371439781827121807140713093ba71a4a97480737043)) = box27136_7_gram37_run0 := by decide +kernel

private def box27136_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram37_run0.bind (run row27136Orientation.signs 32 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940a3409340b210321090bab0a9b398b296b1a5a97493749174a074907454b3ba53b4538143b04390438043b4a154a1978192718271a341a041218093bab498b398))).map Grid.toRows)
private def box27136_7_gram37_run32 : Option (Grid 12) := box27136_7_gram37_run32Rows.map Grid.ofRows
private theorem box27136_7_gram37_run32_eq : (box27136_7_gram37_run0.bind (run row27136Orientation.signs 32 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940a3409340b210321090bab0a9b398b296b1a5a97493749174a074907454b3ba53b4538143b04390438043b4a154a1978192718271a341a041218093bab498b398)) = box27136_7_gram37_run32 := by decide +kernel

private def box27136_7_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram37_run32.bind (run row27136Orientation.signs 16 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940))).map Grid.toRows)
private def box27136_7_gram37_run64 : Option (Grid 12) := box27136_7_gram37_run64Rows.map Grid.ofRows
private theorem box27136_7_gram37_run64_eq : (box27136_7_gram37_run32.bind (run row27136Orientation.signs 16 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940)) = box27136_7_gram37_run64 := by decide +kernel

private theorem box27136_7_gram37_run : box27136_7_gram31_right.bind (run row27136Orientation.signs 80 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940a3409340b210321090bab0a9b398b296b1a5a97493749174a074907454b3ba53b4538143b04390438043b4a154a1978192718271a341a041218093bab498b398b198b1a5a9749374a1749174b9a38473ba538143978184718271218093bab398a197a97493749174b9a371439781827121807140713093ba71a4a97480737043) = box27136_7_gram37_run64 :=
  run_from_eq row27136Orientation.signs 32 48 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940a3409340b210321090bab0a9b398b296b1a5a97493749174a074907454b3ba53b4538143b04390438043b4a154a1978192718271a341a041218093bab498b398b198b1a5a9749374a1749174b9a38473ba538143978184718271218093bab398a197a97493749174b9a371439781827121807140713093ba71a4a97480737043 box27136_7_gram37_run0_eq (run_from_eq row27136Orientation.signs 32 16 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940a3409340b210321090bab0a9b398b296b1a5a97493749174a074907454b3ba53b4538143b04390438043b4a154a1978192718271a341a041218093bab498b398 box27136_7_gram37_run32_eq (box27136_7_gram37_run64_eq))

def box27136_7_gram37 : Tree 12 := .close 80 0xb2a9a9b8a29792b6b296a8b3a2b3b9a3ba539781928182715341a8902180a940a3409340b210321090bab0a9b398b296b1a5a97493749174a074907454b3ba53b4538143b04390438043b4a154a1978192718271a341a041218093bab498b398b198b1a5a9749374a1749174b9a38473ba538143978184718271218093bab398a197a97493749174b9a371439781827121807140713093ba71a4a97480737043
private theorem box27136_7_gram37_checked : box27136_7_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box27136_7_gram37_run (by decide +kernel)

def box27136_7_gram31 : Tree 12 := .split 2 0x82738473 4 7 (-55420805163371) box27136_7_gram32 box27136_7_gram37
private theorem box27136_7_gram31_checked : box27136_7_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box27136_7_gram31_run box27136_7_gram31_left_eq box27136_7_gram31_right_eq box27136_7_gram32_checked box27136_7_gram37_checked

private def box27136_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram30_right.bind (run row27136Orientation.signs 6 0xb9a390436072937480737043))).map Grid.toRows)
private def box27136_7_gram38_run0 : Option (Grid 12) := box27136_7_gram38_run0Rows.map Grid.ofRows
private theorem box27136_7_gram38_run0_eq : (box27136_7_gram30_right.bind (run row27136Orientation.signs 6 0xb9a390436072937480737043)) = box27136_7_gram38_run0 := by decide +kernel

private theorem box27136_7_gram38_run : box27136_7_gram30_right.bind (run row27136Orientation.signs 6 0xb9a390436072937480737043) = box27136_7_gram38_run0 :=
  box27136_7_gram38_run0_eq

private def box27136_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram38_run0 0 0 4 7 (-55420805163371) false).map Grid.toRows)
private def box27136_7_gram38_left : Option (Grid 12) := box27136_7_gram38_leftRows.map Grid.ofRows
private theorem box27136_7_gram38_left_eq : splitChild? row27136Orientation.signs box27136_7_gram38_run0 0 0 4 7 (-55420805163371) false = box27136_7_gram38_left := by decide +kernel

private def box27136_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram38_run0 0 0 4 7 (-55420805163371) true).map Grid.toRows)
private def box27136_7_gram38_right : Option (Grid 12) := box27136_7_gram38_rightRows.map Grid.ofRows
private theorem box27136_7_gram38_right_eq : splitChild? row27136Orientation.signs box27136_7_gram38_run0 0 0 4 7 (-55420805163371) true = box27136_7_gram38_right := by decide +kernel

private def box27136_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram38_left.bind (run row27136Orientation.signs 32 0x706276a9a6976094a6b364729062762161b02190637063a9b0a960a942a7a6976497619763946174a2b361b276926072b06290629271219060a9a6976497b2969276b1a5a974a174a074b9a376926072978192712190218032707140b198a094a974937491749074827371437043))).map Grid.toRows)
private def box27136_7_gram39_run0 : Option (Grid 12) := box27136_7_gram39_run0Rows.map Grid.ofRows
private theorem box27136_7_gram39_run0_eq : (box27136_7_gram38_left.bind (run row27136Orientation.signs 32 0x706276a9a6976094a6b364729062762161b02190637063a9b0a960a942a7a6976497619763946174a2b361b276926072b06290629271219060a9a6976497b2969276b1a5a974a174a074b9a376926072978192712190218032707140b198a094a974937491749074827371437043)) = box27136_7_gram39_run0 := by decide +kernel

private def box27136_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram39_run0.bind (run row27136Orientation.signs 23 0x706276a9a6976094a6b364729062762161b02190637063a9b0a960a942a7a6976497619763946174a2b361b27692))).map Grid.toRows)
private def box27136_7_gram39_run32 : Option (Grid 12) := box27136_7_gram39_run32Rows.map Grid.ofRows
private theorem box27136_7_gram39_run32_eq : (box27136_7_gram39_run0.bind (run row27136Orientation.signs 23 0x706276a9a6976094a6b364729062762161b02190637063a9b0a960a942a7a6976497619763946174a2b361b27692)) = box27136_7_gram39_run32 := by decide +kernel

private theorem box27136_7_gram39_run : box27136_7_gram38_left.bind (run row27136Orientation.signs 55 0x706276a9a6976094a6b364729062762161b02190637063a9b0a960a942a7a6976497619763946174a2b361b276926072b06290629271219060a9a6976497b2969276b1a5a974a174a074b9a376926072978192712190218032707140b198a094a974937491749074827371437043) = box27136_7_gram39_run32 :=
  run_from_eq row27136Orientation.signs 32 23 0x706276a9a6976094a6b364729062762161b02190637063a9b0a960a942a7a6976497619763946174a2b361b276926072b06290629271219060a9a6976497b2969276b1a5a974a174a074b9a376926072978192712190218032707140b198a094a974937491749074827371437043 box27136_7_gram39_run0_eq (box27136_7_gram39_run32_eq)

def box27136_7_gram39 : Tree 12 := .close 55 0x706276a9a6976094a6b364729062762161b02190637063a9b0a960a942a7a6976497619763946174a2b361b276926072b06290629271219060a9a6976497b2969276b1a5a974a174a074b9a376926072978192712190218032707140b198a094a974937491749074827371437043
private theorem box27136_7_gram39_checked : box27136_7_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram39_run (by decide +kernel)

private def box27136_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram38_right.bind (run row27136Orientation.signs 4 0xb9a32180a9748273))).map Grid.toRows)
private def box27136_7_gram40_run0 : Option (Grid 12) := box27136_7_gram40_run0Rows.map Grid.ofRows
private theorem box27136_7_gram40_run0_eq : (box27136_7_gram38_right.bind (run row27136Orientation.signs 4 0xb9a32180a9748273)) = box27136_7_gram40_run0 := by decide +kernel

private theorem box27136_7_gram40_run : box27136_7_gram38_right.bind (run row27136Orientation.signs 4 0xb9a32180a9748273) = box27136_7_gram40_run0 :=
  box27136_7_gram40_run0_eq

private def box27136_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram40_run0 0 0 3 7 (150116134447112) false).map Grid.toRows)
private def box27136_7_gram40_left : Option (Grid 12) := box27136_7_gram40_leftRows.map Grid.ofRows
private theorem box27136_7_gram40_left_eq : splitChild? row27136Orientation.signs box27136_7_gram40_run0 0 0 3 7 (150116134447112) false = box27136_7_gram40_left := by decide +kernel

private def box27136_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram40_run0 0 0 3 7 (150116134447112) true).map Grid.toRows)
private def box27136_7_gram40_right : Option (Grid 12) := box27136_7_gram40_rightRows.map Grid.ofRows
private theorem box27136_7_gram40_right_eq : splitChild? row27136Orientation.signs box27136_7_gram40_run0 0 0 3 7 (150116134447112) true = box27136_7_gram40_right := by decide +kernel

private def box27136_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram40_left.bind (run row27136Orientation.signs 14 0x8273a672a2b321803210b29680439271218084738273807371433210))).map Grid.toRows)
private def box27136_7_gram41_run0 : Option (Grid 12) := box27136_7_gram41_run0Rows.map Grid.ofRows
private theorem box27136_7_gram41_run0_eq : (box27136_7_gram40_left.bind (run row27136Orientation.signs 14 0x8273a672a2b321803210b29680439271218084738273807371433210)) = box27136_7_gram41_run0 := by decide +kernel

private theorem box27136_7_gram41_run : box27136_7_gram40_left.bind (run row27136Orientation.signs 14 0x8273a672a2b321803210b29680439271218084738273807371433210) = box27136_7_gram41_run0 :=
  box27136_7_gram41_run0_eq

private def box27136_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram41_run0 0 0 4 7 (-49708437881606) false).map Grid.toRows)
private def box27136_7_gram41_left : Option (Grid 12) := box27136_7_gram41_leftRows.map Grid.ofRows
private theorem box27136_7_gram41_left_eq : splitChild? row27136Orientation.signs box27136_7_gram41_run0 0 0 4 7 (-49708437881606) false = box27136_7_gram41_left := by decide +kernel

private def box27136_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram41_run0 0 0 4 7 (-49708437881606) true).map Grid.toRows)
private def box27136_7_gram41_right : Option (Grid 12) := box27136_7_gram41_rightRows.map Grid.ofRows
private theorem box27136_7_gram41_right_eq : splitChild? row27136Orientation.signs box27136_7_gram41_run0 0 0 4 7 (-49708437881606) true = box27136_7_gram41_right := by decide +kernel

private def box27136_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram41_left.bind (run row27136Orientation.signs 32 0xa960a640a69764976094a0746072706264a0762076a9a69764976094a6b39062762064a963946094a6b3906263a064a963a9a6976497a6b360b2769263a0637063a9b0a9a697b29692766394a6b3b9a360b276929062927121806370b0a960a9a6976497b29692766394a974a074804376926372607297819271a041714064979276a3749374a17491749074847371437043769292717140))).map Grid.toRows)
private def box27136_7_gram42_run0 : Option (Grid 12) := box27136_7_gram42_run0Rows.map Grid.ofRows
private theorem box27136_7_gram42_run0_eq : (box27136_7_gram41_left.bind (run row27136Orientation.signs 32 0xa960a640a69764976094a0746072706264a0762076a9a69764976094a6b39062762064a963946094a6b3906263a064a963a9a6976497a6b360b2769263a0637063a9b0a9a697b29692766394a6b3b9a360b276929062927121806370b0a960a9a6976497b29692766394a974a074804376926372607297819271a041714064979276a3749374a17491749074847371437043769292717140)) = box27136_7_gram42_run0 := by decide +kernel

private def box27136_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram42_run0.bind (run row27136Orientation.signs 32 0xa960a640a69764976094a0746072706264a0762076a9a69764976094a6b39062762064a963946094a6b3906263a064a963a9a6976497a6b360b2769263a0637063a9b0a9a697b29692766394a6b3b9a360b2769290629271))).map Grid.toRows)
private def box27136_7_gram42_run32 : Option (Grid 12) := box27136_7_gram42_run32Rows.map Grid.ofRows
private theorem box27136_7_gram42_run32_eq : (box27136_7_gram42_run0.bind (run row27136Orientation.signs 32 0xa960a640a69764976094a0746072706264a0762076a9a69764976094a6b39062762064a963946094a6b3906263a064a963a9a6976497a6b360b2769263a0637063a9b0a9a697b29692766394a6b3b9a360b2769290629271)) = box27136_7_gram42_run32 := by decide +kernel

private def box27136_7_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram42_run32.bind (run row27136Orientation.signs 12 0xa960a640a69764976094a0746072706264a0762076a9a697))).map Grid.toRows)
private def box27136_7_gram42_run64 : Option (Grid 12) := box27136_7_gram42_run64Rows.map Grid.ofRows
private theorem box27136_7_gram42_run64_eq : (box27136_7_gram42_run32.bind (run row27136Orientation.signs 12 0xa960a640a69764976094a0746072706264a0762076a9a697)) = box27136_7_gram42_run64 := by decide +kernel

private theorem box27136_7_gram42_run : box27136_7_gram41_left.bind (run row27136Orientation.signs 76 0xa960a640a69764976094a0746072706264a0762076a9a69764976094a6b39062762064a963946094a6b3906263a064a963a9a6976497a6b360b2769263a0637063a9b0a9a697b29692766394a6b3b9a360b276929062927121806370b0a960a9a6976497b29692766394a974a074804376926372607297819271a041714064979276a3749374a17491749074847371437043769292717140) = box27136_7_gram42_run64 :=
  run_from_eq row27136Orientation.signs 32 44 0xa960a640a69764976094a0746072706264a0762076a9a69764976094a6b39062762064a963946094a6b3906263a064a963a9a6976497a6b360b2769263a0637063a9b0a9a697b29692766394a6b3b9a360b276929062927121806370b0a960a9a6976497b29692766394a974a074804376926372607297819271a041714064979276a3749374a17491749074847371437043769292717140 box27136_7_gram42_run0_eq (run_from_eq row27136Orientation.signs 32 12 0xa960a640a69764976094a0746072706264a0762076a9a69764976094a6b39062762064a963946094a6b3906263a064a963a9a6976497a6b360b2769263a0637063a9b0a9a697b29692766394a6b3b9a360b2769290629271 box27136_7_gram42_run32_eq (box27136_7_gram42_run64_eq))

def box27136_7_gram42 : Tree 12 := .close 76 0xa960a640a69764976094a0746072706264a0762076a9a69764976094a6b39062762064a963946094a6b3906263a064a963a9a6976497a6b360b2769263a0637063a9b0a9a697b29692766394a6b3b9a360b276929062927121806370b0a960a9a6976497b29692766394a974a074804376926372607297819271a041714064979276a3749374a17491749074847371437043769292717140
private theorem box27136_7_gram42_checked : box27136_7_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram42_run (by decide +kernel)

private def box27136_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram41_right.bind (run row27136Orientation.signs 32 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7a697649742979276a974a2749074a6b3a2b352b3906276429781b4a063a063a960a9b49852a742a7a69764974297b296927675a49174a074a6b3a2b381437692637254a19781928184718271a0413210b29692766394a974a1749174b9a381437692978192818471827121806497a194a9749374807371437043769292717140))).map Grid.toRows)
private def box27136_7_gram43_run0 : Option (Grid 12) := box27136_7_gram43_run0Rows.map Grid.ofRows
private theorem box27136_7_gram43_run0_eq : (box27136_7_gram41_right.bind (run row27136Orientation.signs 32 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7a697649742979276a974a2749074a6b3a2b352b3906276429781b4a063a063a960a9b49852a742a7a69764974297b296927675a49174a074a6b3a2b381437692637254a19781928184718271a0413210b29692766394a974a1749174b9a381437692978192818471827121806497a194a9749374807371437043769292717140)) = box27136_7_gram43_run0 := by decide +kernel

private def box27136_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram43_run0.bind (run row27136Orientation.signs 32 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7a697649742979276a974a2749074a6b3a2b352b3906276429781b4a063a063a960a9b49852a742a7a69764974297b296927675a49174a074a6b3a2b381437692))).map Grid.toRows)
private def box27136_7_gram43_run32 : Option (Grid 12) := box27136_7_gram43_run32Rows.map Grid.ofRows
private theorem box27136_7_gram43_run32_eq : (box27136_7_gram43_run0.bind (run row27136Orientation.signs 32 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7a697649742979276a974a2749074a6b3a2b352b3906276429781b4a063a063a960a9b49852a742a7a69764974297b296927675a49174a074a6b3a2b381437692)) = box27136_7_gram43_run32 := by decide +kernel

private def box27136_7_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram43_run32.bind (run row27136Orientation.signs 18 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7))).map Grid.toRows)
private def box27136_7_gram43_run64 : Option (Grid 12) := box27136_7_gram43_run64Rows.map Grid.ofRows
private theorem box27136_7_gram43_run64_eq : (box27136_7_gram43_run32.bind (run row27136Orientation.signs 18 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7)) = box27136_7_gram43_run64 := by decide +kernel

private theorem box27136_7_gram43_run : box27136_7_gram41_right.bind (run row27136Orientation.signs 82 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7a697649742979276a974a2749074a6b3a2b352b3906276429781b4a063a063a960a9b49852a742a7a69764974297b296927675a49174a074a6b3a2b381437692637254a19781928184718271a0413210b29692766394a974a1749174b9a381437692978192818471827121806497a194a9749374807371437043769292717140) = box27136_7_gram43_run64 :=
  run_from_eq row27136Orientation.signs 32 50 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7a697649742979276a974a2749074a6b3a2b352b3906276429781b4a063a063a960a9b49852a742a7a69764974297b296927675a49174a074a6b3a2b381437692637254a19781928184718271a0413210b29692766394a974a1749174b9a381437692978192818471827121806497a194a9749374807371437043769292717140 box27136_7_gram43_run0_eq (run_from_eq row27136Orientation.signs 32 18 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7a697649742979276a974a2749074a6b3a2b352b3906276429781b4a063a063a960a9b49852a742a7a69764974297b296927675a49174a074a6b3a2b381437692 box27136_7_gram43_run32_eq (box27136_7_gram43_run64_eq))

def box27136_7_gram43 : Tree 12 := .close 82 0x506465b354b365a350a364726372a072607270627642502132ba76a964a963a960a942a7a697649742979276a974a2749074a6b3a2b352b3906276429781b4a063a063a960a9b49852a742a7a69764974297b296927675a49174a074a6b3a2b381437692637254a19781928184718271a0413210b29692766394a974a1749174b9a381437692978192818471827121806497a194a9749374807371437043769292717140
private theorem box27136_7_gram43_checked : box27136_7_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box27136_7_gram43_run (by decide +kernel)

def box27136_7_gram41 : Tree 12 := .split 14 0x8273a672a2b321803210b29680439271218084738273807371433210 4 7 (-49708437881606) box27136_7_gram42 box27136_7_gram43
private theorem box27136_7_gram41_checked : box27136_7_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box27136_7_gram41_run box27136_7_gram41_left_eq box27136_7_gram41_right_eq box27136_7_gram42_checked box27136_7_gram43_checked

private def box27136_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram40_right.bind (run row27136Orientation.signs 19 0x732032baa297b2969276b9a3ba53769297819281827121807140a37493748273807371437043))).map Grid.toRows)
private def box27136_7_gram44_run0 : Option (Grid 12) := box27136_7_gram44_run0Rows.map Grid.ofRows
private theorem box27136_7_gram44_run0_eq : (box27136_7_gram40_right.bind (run row27136Orientation.signs 19 0x732032baa297b2969276b9a3ba53769297819281827121807140a37493748273807371437043)) = box27136_7_gram44_run0 := by decide +kernel

private theorem box27136_7_gram44_run : box27136_7_gram40_right.bind (run row27136Orientation.signs 19 0x732032baa297b2969276b9a3ba53769297819281827121807140a37493748273807371437043) = box27136_7_gram44_run0 :=
  box27136_7_gram44_run0_eq

def box27136_7_gram44 : Tree 12 := .close 19 0x732032baa297b2969276b9a3ba53769297819281827121807140a37493748273807371437043
private theorem box27136_7_gram44_checked : box27136_7_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27136_7_gram44_run (by decide +kernel)

def box27136_7_gram40 : Tree 12 := .split 4 0xb9a32180a9748273 3 7 (150116134447112) box27136_7_gram41 box27136_7_gram44
private theorem box27136_7_gram40_checked : box27136_7_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram40_run box27136_7_gram40_left_eq box27136_7_gram40_right_eq box27136_7_gram41_checked box27136_7_gram44_checked

def box27136_7_gram38 : Tree 12 := .split 6 0xb9a390436072937480737043 4 7 (-55420805163371) box27136_7_gram39 box27136_7_gram40
private theorem box27136_7_gram38_checked : box27136_7_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram38_run box27136_7_gram38_left_eq box27136_7_gram38_right_eq box27136_7_gram39_checked box27136_7_gram40_checked

def box27136_7_gram30 : Tree 12 := .split 5 0xb0a3a1947194a094a974 3 7 (138790687257739) box27136_7_gram31 box27136_7_gram38
theorem box27136_7_gram30_checked : box27136_7_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box27136_7_gram30_run box27136_7_gram30_left_eq box27136_7_gram30_right_eq box27136_7_gram31_checked box27136_7_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
