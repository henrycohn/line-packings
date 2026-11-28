module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds

/-! # Gram checks for row 27689 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_10_gram57_run : box27689_10_gram31_right.bind (run row27689Orientation.signs 0 0x0) = box27689_10_gram31_right :=
  run_from_zero row27689Orientation.signs 0 box27689_10_gram31_right

private def box27689_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram31_right 0 0 1 7 (-47045584883691) false).map Grid.toRows)
private def box27689_10_gram57_left : Option (Grid 12) := box27689_10_gram57_leftRows.map Grid.ofRows
private theorem box27689_10_gram57_left_eq : splitChild? row27689Orientation.signs box27689_10_gram31_right 0 0 1 7 (-47045584883691) false = box27689_10_gram57_left := by decide +kernel

private def box27689_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram31_right 0 0 1 7 (-47045584883691) true).map Grid.toRows)
private def box27689_10_gram57_right : Option (Grid 12) := box27689_10_gram57_rightRows.map Grid.ofRows
private theorem box27689_10_gram57_right_eq : splitChild? row27689Orientation.signs box27689_10_gram31_right 0 0 1 7 (-47045584883691) true = box27689_10_gram57_right := by decide +kernel

private def box27689_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram57_left.bind (run row27689Orientation.signs 5 0x75a19541a18754718271))).map Grid.toRows)
private def box27689_10_gram58_run0 : Option (Grid 12) := box27689_10_gram58_run0Rows.map Grid.ofRows
private theorem box27689_10_gram58_run0_eq : (box27689_10_gram57_left.bind (run row27689Orientation.signs 5 0x75a19541a18754718271)) = box27689_10_gram58_run0 := by decide +kernel

private theorem box27689_10_gram58_run : box27689_10_gram57_left.bind (run row27689Orientation.signs 5 0x75a19541a18754718271) = box27689_10_gram58_run0 :=
  box27689_10_gram58_run0_eq

private def box27689_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram58_run0 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27689_10_gram58_left : Option (Grid 12) := box27689_10_gram58_leftRows.map Grid.ofRows
private theorem box27689_10_gram58_left_eq : splitChild? row27689Orientation.signs box27689_10_gram58_run0 0 0 3 7 (95818242043254) false = box27689_10_gram58_left := by decide +kernel

private def box27689_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram58_run0 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27689_10_gram58_right : Option (Grid 12) := box27689_10_gram58_rightRows.map Grid.ofRows
private theorem box27689_10_gram58_right_eq : splitChild? row27689Orientation.signs box27689_10_gram58_run0 0 0 3 7 (95818242043254) true = box27689_10_gram58_right := by decide +kernel

private def box27689_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram58_left.bind (run row27689Orientation.signs 6 0x5073705143a775a3a471a387))).map Grid.toRows)
private def box27689_10_gram59_run0 : Option (Grid 12) := box27689_10_gram59_run0Rows.map Grid.ofRows
private theorem box27689_10_gram59_run0_eq : (box27689_10_gram58_left.bind (run row27689Orientation.signs 6 0x5073705143a775a3a471a387)) = box27689_10_gram59_run0 := by decide +kernel

private theorem box27689_10_gram59_run : box27689_10_gram58_left.bind (run row27689Orientation.signs 6 0x5073705143a775a3a471a387) = box27689_10_gram59_run0 :=
  box27689_10_gram59_run0_eq

private def box27689_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram59_run0 0 0 1 7 (-58365517893412) false).map Grid.toRows)
private def box27689_10_gram59_left : Option (Grid 12) := box27689_10_gram59_leftRows.map Grid.ofRows
private theorem box27689_10_gram59_left_eq : splitChild? row27689Orientation.signs box27689_10_gram59_run0 0 0 1 7 (-58365517893412) false = box27689_10_gram59_left := by decide +kernel

private def box27689_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram59_run0 0 0 1 7 (-58365517893412) true).map Grid.toRows)
private def box27689_10_gram59_right : Option (Grid 12) := box27689_10_gram59_rightRows.map Grid.ofRows
private theorem box27689_10_gram59_right_eq : splitChild? row27689Orientation.signs box27689_10_gram59_run0 0 0 1 7 (-58365517893412) true = box27689_10_gram59_right := by decide +kernel

private def box27689_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram59_left.bind (run row27689Orientation.signs 10 0x857170515031b37575a386715471537182717031))).map Grid.toRows)
private def box27689_10_gram60_run0 : Option (Grid 12) := box27689_10_gram60_run0Rows.map Grid.ofRows
private theorem box27689_10_gram60_run0_eq : (box27689_10_gram59_left.bind (run row27689Orientation.signs 10 0x857170515031b37575a386715471537182717031)) = box27689_10_gram60_run0 := by decide +kernel

private theorem box27689_10_gram60_run : box27689_10_gram59_left.bind (run row27689Orientation.signs 10 0x857170515031b37575a386715471537182717031) = box27689_10_gram60_run0 :=
  box27689_10_gram60_run0_eq

private def box27689_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram60_run0 0 0 3 7 (84614898436102) false).map Grid.toRows)
private def box27689_10_gram60_left : Option (Grid 12) := box27689_10_gram60_leftRows.map Grid.ofRows
private theorem box27689_10_gram60_left_eq : splitChild? row27689Orientation.signs box27689_10_gram60_run0 0 0 3 7 (84614898436102) false = box27689_10_gram60_left := by decide +kernel

private def box27689_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram60_run0 0 0 3 7 (84614898436102) true).map Grid.toRows)
private def box27689_10_gram60_right : Option (Grid 12) := box27689_10_gram60_rightRows.map Grid.ofRows
private theorem box27689_10_gram60_right_eq : splitChild? row27689Orientation.signs box27689_10_gram60_run0 0 0 3 7 (84614898436102) true = box27689_10_gram60_right := by decide +kernel

private def box27689_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram60_left.bind (run row27689Orientation.signs 32 0xb18686b5617585b4b574b174b562763276b1b781b2815471b26182618621b49063b852b6b186b17663756175827352732173b072b56286b1b281b261862176213270b176617575a3b193b08382735273217353717051762121803270b375b175617575a3b193b573857380735371705161a5b37575a38273847153714031a387a18775a3817391436372437170313270))).map Grid.toRows)
private def box27689_10_gram61_run0 : Option (Grid 12) := box27689_10_gram61_run0Rows.map Grid.ofRows
private theorem box27689_10_gram61_run0_eq : (box27689_10_gram60_left.bind (run row27689Orientation.signs 32 0xb18686b5617585b4b574b174b562763276b1b781b2815471b26182618621b49063b852b6b186b17663756175827352732173b072b56286b1b281b261862176213270b176617575a3b193b08382735273217353717051762121803270b375b175617575a3b193b573857380735371705161a5b37575a38273847153714031a387a18775a3817391436372437170313270)) = box27689_10_gram61_run0 := by decide +kernel

private def box27689_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram61_run0.bind (run row27689Orientation.signs 32 0xb18686b5617585b4b574b174b562763276b1b781b2815471b26182618621b49063b852b6b186b17663756175827352732173b072b56286b1b281b261862176213270b176617575a3b193b08382735273))).map Grid.toRows)
private def box27689_10_gram61_run32 : Option (Grid 12) := box27689_10_gram61_run32Rows.map Grid.ofRows
private theorem box27689_10_gram61_run32_eq : (box27689_10_gram61_run0.bind (run row27689Orientation.signs 32 0xb18686b5617585b4b574b174b562763276b1b781b2815471b26182618621b49063b852b6b186b17663756175827352732173b072b56286b1b281b261862176213270b176617575a3b193b08382735273)) = box27689_10_gram61_run32 := by decide +kernel

private def box27689_10_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram61_run32.bind (run row27689Orientation.signs 8 0xb18686b5617585b4b574b174b5627632))).map Grid.toRows)
private def box27689_10_gram61_run64 : Option (Grid 12) := box27689_10_gram61_run64Rows.map Grid.ofRows
private theorem box27689_10_gram61_run64_eq : (box27689_10_gram61_run32.bind (run row27689Orientation.signs 8 0xb18686b5617585b4b574b174b5627632)) = box27689_10_gram61_run64 := by decide +kernel

private theorem box27689_10_gram61_run : box27689_10_gram60_left.bind (run row27689Orientation.signs 72 0xb18686b5617585b4b574b174b562763276b1b781b2815471b26182618621b49063b852b6b186b17663756175827352732173b072b56286b1b281b261862176213270b176617575a3b193b08382735273217353717051762121803270b375b175617575a3b193b573857380735371705161a5b37575a38273847153714031a387a18775a3817391436372437170313270) = box27689_10_gram61_run64 :=
  run_from_eq row27689Orientation.signs 32 40 0xb18686b5617585b4b574b174b562763276b1b781b2815471b26182618621b49063b852b6b186b17663756175827352732173b072b56286b1b281b261862176213270b176617575a3b193b08382735273217353717051762121803270b375b175617575a3b193b573857380735371705161a5b37575a38273847153714031a387a18775a3817391436372437170313270 box27689_10_gram61_run0_eq (run_from_eq row27689Orientation.signs 32 8 0xb18686b5617585b4b574b174b562763276b1b781b2815471b26182618621b49063b852b6b186b17663756175827352732173b072b56286b1b281b261862176213270b176617575a3b193b08382735273 box27689_10_gram61_run32_eq (box27689_10_gram61_run64_eq))

def box27689_10_gram61 : Tree 12 := .close 72 0xb18686b5617585b4b574b174b562763276b1b781b2815471b26182618621b49063b852b6b186b17663756175827352732173b072b56286b1b281b261862176213270b176617575a3b193b08382735273217353717051762121803270b375b175617575a3b193b573857380735371705161a5b37575a38273847153714031a387a18775a3817391436372437170313270
private theorem box27689_10_gram61_checked : box27689_10_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram61_run (by decide +kernel)

private def box27689_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram60_right.bind (run row27689Orientation.signs 32 0xb0838073805370b2b072b781b2815371b26170515031218085b995b8b576b176617575a3b193b0838573827380739543957185715471537170517621218032709840b3756175618475a38273807376b2b2818471537170515031403121803270a3876485b17575a3b1939873b5738573827381738073914353714371327170313270))).map Grid.toRows)
private def box27689_10_gram62_run0 : Option (Grid 12) := box27689_10_gram62_run0Rows.map Grid.ofRows
private theorem box27689_10_gram62_run0_eq : (box27689_10_gram60_right.bind (run row27689Orientation.signs 32 0xb0838073805370b2b072b781b2815371b26170515031218085b995b8b576b176617575a3b193b0838573827380739543957185715471537170517621218032709840b3756175618475a38273807376b2b2818471537170515031403121803270a3876485b17575a3b1939873b5738573827381738073914353714371327170313270)) = box27689_10_gram62_run0 := by decide +kernel

private def box27689_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram62_run0.bind (run row27689Orientation.signs 32 0xb0838073805370b2b072b781b2815371b26170515031218085b995b8b576b176617575a3b193b0838573827380739543957185715471537170517621218032709840))).map Grid.toRows)
private def box27689_10_gram62_run32 : Option (Grid 12) := box27689_10_gram62_run32Rows.map Grid.ofRows
private theorem box27689_10_gram62_run32_eq : (box27689_10_gram62_run0.bind (run row27689Orientation.signs 32 0xb0838073805370b2b072b781b2815371b26170515031218085b995b8b576b176617575a3b193b0838573827380739543957185715471537170517621218032709840)) = box27689_10_gram62_run32 := by decide +kernel

private def box27689_10_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram62_run32.bind (run row27689Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27689_10_gram62_run64 : Option (Grid 12) := box27689_10_gram62_run64Rows.map Grid.ofRows
private theorem box27689_10_gram62_run64_eq : (box27689_10_gram62_run32.bind (run row27689Orientation.signs 1 0xb083)) = box27689_10_gram62_run64 := by decide +kernel

private theorem box27689_10_gram62_run : box27689_10_gram60_right.bind (run row27689Orientation.signs 65 0xb0838073805370b2b072b781b2815371b26170515031218085b995b8b576b176617575a3b193b0838573827380739543957185715471537170517621218032709840b3756175618475a38273807376b2b2818471537170515031403121803270a3876485b17575a3b1939873b5738573827381738073914353714371327170313270) = box27689_10_gram62_run64 :=
  run_from_eq row27689Orientation.signs 32 33 0xb0838073805370b2b072b781b2815371b26170515031218085b995b8b576b176617575a3b193b0838573827380739543957185715471537170517621218032709840b3756175618475a38273807376b2b2818471537170515031403121803270a3876485b17575a3b1939873b5738573827381738073914353714371327170313270 box27689_10_gram62_run0_eq (run_from_eq row27689Orientation.signs 32 1 0xb0838073805370b2b072b781b2815371b26170515031218085b995b8b576b176617575a3b193b0838573827380739543957185715471537170517621218032709840 box27689_10_gram62_run32_eq (box27689_10_gram62_run64_eq))

def box27689_10_gram62 : Tree 12 := .close 65 0xb0838073805370b2b072b781b2815371b26170515031218085b995b8b576b176617575a3b193b0838573827380739543957185715471537170517621218032709840b3756175618475a38273807376b2b2818471537170515031403121803270a3876485b17575a3b1939873b5738573827381738073914353714371327170313270
private theorem box27689_10_gram62_checked : box27689_10_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram62_run (by decide +kernel)

def box27689_10_gram60 : Tree 12 := .split 10 0x857170515031b37575a386715471537182717031 3 7 (84614898436102) box27689_10_gram61 box27689_10_gram62
private theorem box27689_10_gram60_checked : box27689_10_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram60_run box27689_10_gram60_left_eq box27689_10_gram60_right_eq box27689_10_gram61_checked box27689_10_gram62_checked

private def box27689_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram59_right.bind (run row27689Orientation.signs 9 0x61a5b375b17575a3b57353717051a1878173))).map Grid.toRows)
private def box27689_10_gram63_run0 : Option (Grid 12) := box27689_10_gram63_run0Rows.map Grid.ofRows
private theorem box27689_10_gram63_run0_eq : (box27689_10_gram59_right.bind (run row27689Orientation.signs 9 0x61a5b375b17575a3b57353717051a1878173)) = box27689_10_gram63_run0 := by decide +kernel

private theorem box27689_10_gram63_run : box27689_10_gram59_right.bind (run row27689Orientation.signs 9 0x61a5b375b17575a3b57353717051a1878173) = box27689_10_gram63_run0 :=
  box27689_10_gram63_run0_eq

private def box27689_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram63_run0 0 0 3 7 (84614898436102) false).map Grid.toRows)
private def box27689_10_gram63_left : Option (Grid 12) := box27689_10_gram63_leftRows.map Grid.ofRows
private theorem box27689_10_gram63_left_eq : splitChild? row27689Orientation.signs box27689_10_gram63_run0 0 0 3 7 (84614898436102) false = box27689_10_gram63_left := by decide +kernel

private def box27689_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram63_run0 0 0 3 7 (84614898436102) true).map Grid.toRows)
private def box27689_10_gram63_right : Option (Grid 12) := box27689_10_gram63_rightRows.map Grid.ofRows
private theorem box27689_10_gram63_right_eq : splitChild? row27689Orientation.signs box27689_10_gram63_run0 0 0 3 7 (84614898436102) true = box27689_10_gram63_right := by decide +kernel

private def box27689_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram63_left.bind (run row27689Orientation.signs 32 0xb741b46064b864b7b17664856175b184b0846072763286b176b1b7818621b49063b8b17663756175b193b083b07286b1b371b26186217621b176617575a3b19353717621b375b175617575a376b2857154715371b2a875a3ba73b5738273b17321738471537140313270a387b37575a381738073914363725371437170313270))).map Grid.toRows)
private def box27689_10_gram64_run0 : Option (Grid 12) := box27689_10_gram64_run0Rows.map Grid.ofRows
private theorem box27689_10_gram64_run0_eq : (box27689_10_gram63_left.bind (run row27689Orientation.signs 32 0xb741b46064b864b7b17664856175b184b0846072763286b176b1b7818621b49063b8b17663756175b193b083b07286b1b371b26186217621b176617575a3b19353717621b375b175617575a376b2857154715371b2a875a3ba73b5738273b17321738471537140313270a387b37575a381738073914363725371437170313270)) = box27689_10_gram64_run0 := by decide +kernel

private def box27689_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram64_run0.bind (run row27689Orientation.signs 32 0xb741b46064b864b7b17664856175b184b0846072763286b176b1b7818621b49063b8b17663756175b193b083b07286b1b371b26186217621b176617575a3b193))).map Grid.toRows)
private def box27689_10_gram64_run32 : Option (Grid 12) := box27689_10_gram64_run32Rows.map Grid.ofRows
private theorem box27689_10_gram64_run32_eq : (box27689_10_gram64_run0.bind (run row27689Orientation.signs 32 0xb741b46064b864b7b17664856175b184b0846072763286b176b1b7818621b49063b8b17663756175b193b083b07286b1b371b26186217621b176617575a3b193)) = box27689_10_gram64_run32 := by decide +kernel

private theorem box27689_10_gram64_run : box27689_10_gram63_left.bind (run row27689Orientation.signs 64 0xb741b46064b864b7b17664856175b184b0846072763286b176b1b7818621b49063b8b17663756175b193b083b07286b1b371b26186217621b176617575a3b19353717621b375b175617575a376b2857154715371b2a875a3ba73b5738273b17321738471537140313270a387b37575a381738073914363725371437170313270) = box27689_10_gram64_run32 :=
  run_from_eq row27689Orientation.signs 32 32 0xb741b46064b864b7b17664856175b184b0846072763286b176b1b7818621b49063b8b17663756175b193b083b07286b1b371b26186217621b176617575a3b19353717621b375b175617575a376b2857154715371b2a875a3ba73b5738273b17321738471537140313270a387b37575a381738073914363725371437170313270 box27689_10_gram64_run0_eq (box27689_10_gram64_run32_eq)

def box27689_10_gram64 : Tree 12 := .close 64 0xb741b46064b864b7b17664856175b184b0846072763286b176b1b7818621b49063b8b17663756175b193b083b07286b1b371b26186217621b176617575a3b19353717621b375b175617575a376b2857154715371b2a875a3ba73b5738273b17321738471537140313270a387b37575a381738073914363725371437170313270
private theorem box27689_10_gram64_checked : box27689_10_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram64_run (by decide +kernel)

private def box27689_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram63_right.bind (run row27689Orientation.signs 32 0x84b0b490b48080b990b8b083807370b2b072b781b26170519840b176617575a3b193b08380735371705150317621b375617575a3b57376b2b2815371827140312180a387b17575a38273b1738173807391435371437170313270))).map Grid.toRows)
private def box27689_10_gram65_run0 : Option (Grid 12) := box27689_10_gram65_run0Rows.map Grid.ofRows
private theorem box27689_10_gram65_run0_eq : (box27689_10_gram63_right.bind (run row27689Orientation.signs 32 0x84b0b490b48080b990b8b083807370b2b072b781b26170519840b176617575a3b193b08380735371705150317621b375617575a3b57376b2b2815371827140312180a387b17575a38273b1738173807391435371437170313270)) = box27689_10_gram65_run0 := by decide +kernel

private def box27689_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram65_run0.bind (run row27689Orientation.signs 13 0x84b0b490b48080b990b8b083807370b2b072b781b26170519840))).map Grid.toRows)
private def box27689_10_gram65_run32 : Option (Grid 12) := box27689_10_gram65_run32Rows.map Grid.ofRows
private theorem box27689_10_gram65_run32_eq : (box27689_10_gram65_run0.bind (run row27689Orientation.signs 13 0x84b0b490b48080b990b8b083807370b2b072b781b26170519840)) = box27689_10_gram65_run32 := by decide +kernel

private theorem box27689_10_gram65_run : box27689_10_gram63_right.bind (run row27689Orientation.signs 45 0x84b0b490b48080b990b8b083807370b2b072b781b26170519840b176617575a3b193b08380735371705150317621b375617575a3b57376b2b2815371827140312180a387b17575a38273b1738173807391435371437170313270) = box27689_10_gram65_run32 :=
  run_from_eq row27689Orientation.signs 32 13 0x84b0b490b48080b990b8b083807370b2b072b781b26170519840b176617575a3b193b08380735371705150317621b375617575a3b57376b2b2815371827140312180a387b17575a38273b1738173807391435371437170313270 box27689_10_gram65_run0_eq (box27689_10_gram65_run32_eq)

def box27689_10_gram65 : Tree 12 := .close 45 0x84b0b490b48080b990b8b083807370b2b072b781b26170519840b176617575a3b193b08380735371705150317621b375617575a3b57376b2b2815371827140312180a387b17575a38273b1738173807391435371437170313270
private theorem box27689_10_gram65_checked : box27689_10_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram65_run (by decide +kernel)

def box27689_10_gram63 : Tree 12 := .split 9 0x61a5b375b17575a3b57353717051a1878173 3 7 (84614898436102) box27689_10_gram64 box27689_10_gram65
private theorem box27689_10_gram63_checked : box27689_10_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram63_run box27689_10_gram63_left_eq box27689_10_gram63_right_eq box27689_10_gram64_checked box27689_10_gram65_checked

def box27689_10_gram59 : Tree 12 := .split 6 0x5073705143a775a3a471a387 1 7 (-58365517893412) box27689_10_gram60 box27689_10_gram63
private theorem box27689_10_gram59_checked : box27689_10_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram59_run box27689_10_gram59_left_eq box27689_10_gram59_right_eq box27689_10_gram60_checked box27689_10_gram63_checked

private def box27689_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram58_right.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_10_gram66_run0 : Option (Grid 12) := box27689_10_gram66_run0Rows.map Grid.ofRows
private theorem box27689_10_gram66_run0_eq : (box27689_10_gram58_right.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_10_gram66_run0 := by decide +kernel

private theorem box27689_10_gram66_run : box27689_10_gram58_right.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_10_gram66_run0 :=
  box27689_10_gram66_run0_eq

private def box27689_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram66_run0 0 0 1 7 (-58365517893412) false).map Grid.toRows)
private def box27689_10_gram66_left : Option (Grid 12) := box27689_10_gram66_leftRows.map Grid.ofRows
private theorem box27689_10_gram66_left_eq : splitChild? row27689Orientation.signs box27689_10_gram66_run0 0 0 1 7 (-58365517893412) false = box27689_10_gram66_left := by decide +kernel

private def box27689_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram66_run0 0 0 1 7 (-58365517893412) true).map Grid.toRows)
private def box27689_10_gram66_right : Option (Grid 12) := box27689_10_gram66_rightRows.map Grid.ofRows
private theorem box27689_10_gram66_right_eq : splitChild? row27689Orientation.signs box27689_10_gram66_run0 0 0 1 7 (-58365517893412) true = box27689_10_gram66_right := by decide +kernel

private def box27689_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram66_left.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_10_gram67_run0 : Option (Grid 12) := box27689_10_gram67_run0Rows.map Grid.ofRows
private theorem box27689_10_gram67_run0_eq : (box27689_10_gram66_left.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_10_gram67_run0 := by decide +kernel

private theorem box27689_10_gram67_run : box27689_10_gram66_left.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_10_gram67_run0 :=
  box27689_10_gram67_run0_eq

def box27689_10_gram67 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_10_gram67_checked : box27689_10_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram67_run (by decide +kernel)

private def box27689_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram66_right.bind (run row27689Orientation.signs 10 0xb19391434351b37575a3b5735471537143717031))).map Grid.toRows)
private def box27689_10_gram68_run0 : Option (Grid 12) := box27689_10_gram68_run0Rows.map Grid.ofRows
private theorem box27689_10_gram68_run0_eq : (box27689_10_gram66_right.bind (run row27689Orientation.signs 10 0xb19391434351b37575a3b5735471537143717031)) = box27689_10_gram68_run0 := by decide +kernel

private theorem box27689_10_gram68_run : box27689_10_gram66_right.bind (run row27689Orientation.signs 10 0xb19391434351b37575a3b5735471537143717031) = box27689_10_gram68_run0 :=
  box27689_10_gram68_run0_eq

private def box27689_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram68_run0 0 0 3 7 (107021585650406) false).map Grid.toRows)
private def box27689_10_gram68_left : Option (Grid 12) := box27689_10_gram68_leftRows.map Grid.ofRows
private theorem box27689_10_gram68_left_eq : splitChild? row27689Orientation.signs box27689_10_gram68_run0 0 0 3 7 (107021585650406) false = box27689_10_gram68_left := by decide +kernel

private def box27689_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram68_run0 0 0 3 7 (107021585650406) true).map Grid.toRows)
private def box27689_10_gram68_right : Option (Grid 12) := box27689_10_gram68_rightRows.map Grid.ofRows
private theorem box27689_10_gram68_right_eq : splitChild? row27689Orientation.signs box27689_10_gram68_run0 0 0 3 7 (107021585650406) true = box27689_10_gram68_right := by decide +kernel

private def box27689_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram68_left.bind (run row27689Orientation.signs 32 0x85b995b885a7b57695a375a3b5738573537176212180a9409840617575a3a07376b2b2819571a47153718271a05140312180a387a18761a5b17575a39873b5738273a173817380735371437170313270))).map Grid.toRows)
private def box27689_10_gram69_run0 : Option (Grid 12) := box27689_10_gram69_run0Rows.map Grid.ofRows
private theorem box27689_10_gram69_run0_eq : (box27689_10_gram68_left.bind (run row27689Orientation.signs 32 0x85b995b885a7b57695a375a3b5738573537176212180a9409840617575a3a07376b2b2819571a47153718271a05140312180a387a18761a5b17575a39873b5738273a173817380735371437170313270)) = box27689_10_gram69_run0 := by decide +kernel

private def box27689_10_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram69_run0.bind (run row27689Orientation.signs 8 0x85b995b885a7b57695a375a3b5738573))).map Grid.toRows)
private def box27689_10_gram69_run32 : Option (Grid 12) := box27689_10_gram69_run32Rows.map Grid.ofRows
private theorem box27689_10_gram69_run32_eq : (box27689_10_gram69_run0.bind (run row27689Orientation.signs 8 0x85b995b885a7b57695a375a3b5738573)) = box27689_10_gram69_run32 := by decide +kernel

private theorem box27689_10_gram69_run : box27689_10_gram68_left.bind (run row27689Orientation.signs 40 0x85b995b885a7b57695a375a3b5738573537176212180a9409840617575a3a07376b2b2819571a47153718271a05140312180a387a18761a5b17575a39873b5738273a173817380735371437170313270) = box27689_10_gram69_run32 :=
  run_from_eq row27689Orientation.signs 32 8 0x85b995b885a7b57695a375a3b5738573537176212180a9409840617575a3a07376b2b2819571a47153718271a05140312180a387a18761a5b17575a39873b5738273a173817380735371437170313270 box27689_10_gram69_run0_eq (box27689_10_gram69_run32_eq)

def box27689_10_gram69 : Tree 12 := .close 40 0x85b995b885a7b57695a375a3b5738573537176212180a9409840617575a3a07376b2b2819571a47153718271a05140312180a387a18761a5b17575a39873b5738273a173817380735371437170313270
private theorem box27689_10_gram69_checked : box27689_10_gram69.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram69_run (by decide +kernel)

private def box27689_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram68_right.bind (run row27689Orientation.signs 3 0x53a7a3877531))).map Grid.toRows)
private def box27689_10_gram70_run0 : Option (Grid 12) := box27689_10_gram70_run0Rows.map Grid.ofRows
private theorem box27689_10_gram70_run0_eq : (box27689_10_gram68_right.bind (run row27689Orientation.signs 3 0x53a7a3877531)) = box27689_10_gram70_run0 := by decide +kernel

private theorem box27689_10_gram70_run : box27689_10_gram68_right.bind (run row27689Orientation.signs 3 0x53a7a3877531) = box27689_10_gram70_run0 :=
  box27689_10_gram70_run0_eq

def box27689_10_gram70 : Tree 12 := .close 3 0x53a7a3877531
private theorem box27689_10_gram70_checked : box27689_10_gram70.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram70_run (by decide +kernel)

def box27689_10_gram68 : Tree 12 := .split 10 0xb19391434351b37575a3b5735471537143717031 3 7 (107021585650406) box27689_10_gram69 box27689_10_gram70
private theorem box27689_10_gram68_checked : box27689_10_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram68_run box27689_10_gram68_left_eq box27689_10_gram68_right_eq box27689_10_gram69_checked box27689_10_gram70_checked

def box27689_10_gram66 : Tree 12 := .split 2 0x75a3a387 1 7 (-58365517893412) box27689_10_gram67 box27689_10_gram68
private theorem box27689_10_gram66_checked : box27689_10_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram66_run box27689_10_gram66_left_eq box27689_10_gram66_right_eq box27689_10_gram67_checked box27689_10_gram68_checked

def box27689_10_gram58 : Tree 12 := .split 5 0x75a19541a18754718271 3 7 (95818242043254) box27689_10_gram59 box27689_10_gram66
private theorem box27689_10_gram58_checked : box27689_10_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram58_run box27689_10_gram58_left_eq box27689_10_gram58_right_eq box27689_10_gram59_checked box27689_10_gram66_checked

private def box27689_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram57_right.bind (run row27689Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27689_10_gram71_run0 : Option (Grid 12) := box27689_10_gram71_run0Rows.map Grid.ofRows
private theorem box27689_10_gram71_run0_eq : (box27689_10_gram57_right.bind (run row27689Orientation.signs 1 0x7541)) = box27689_10_gram71_run0 := by decide +kernel

private theorem box27689_10_gram71_run : box27689_10_gram57_right.bind (run row27689Orientation.signs 1 0x7541) = box27689_10_gram71_run0 :=
  box27689_10_gram71_run0_eq

private def box27689_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram71_run0 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27689_10_gram71_left : Option (Grid 12) := box27689_10_gram71_leftRows.map Grid.ofRows
private theorem box27689_10_gram71_left_eq : splitChild? row27689Orientation.signs box27689_10_gram71_run0 0 0 3 7 (95818242043254) false = box27689_10_gram71_left := by decide +kernel

private def box27689_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram71_run0 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27689_10_gram71_right : Option (Grid 12) := box27689_10_gram71_rightRows.map Grid.ofRows
private theorem box27689_10_gram71_right_eq : splitChild? row27689Orientation.signs box27689_10_gram71_run0 0 0 3 7 (95818242043254) true = box27689_10_gram71_right := by decide +kernel

private def box27689_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram71_left.bind (run row27689Orientation.signs 8 0x43a7b1939143a47143a7b387a387a187))).map Grid.toRows)
private def box27689_10_gram72_run0 : Option (Grid 12) := box27689_10_gram72_run0Rows.map Grid.ofRows
private theorem box27689_10_gram72_run0_eq : (box27689_10_gram71_left.bind (run row27689Orientation.signs 8 0x43a7b1939143a47143a7b387a387a187)) = box27689_10_gram72_run0 := by decide +kernel

private theorem box27689_10_gram72_run : box27689_10_gram71_left.bind (run row27689Orientation.signs 8 0x43a7b1939143a47143a7b387a387a187) = box27689_10_gram72_run0 :=
  box27689_10_gram72_run0_eq

private def box27689_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram72_run0 0 0 1 7 (-35725651873971) false).map Grid.toRows)
private def box27689_10_gram72_left : Option (Grid 12) := box27689_10_gram72_leftRows.map Grid.ofRows
private theorem box27689_10_gram72_left_eq : splitChild? row27689Orientation.signs box27689_10_gram72_run0 0 0 1 7 (-35725651873971) false = box27689_10_gram72_left := by decide +kernel

private def box27689_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram72_run0 0 0 1 7 (-35725651873971) true).map Grid.toRows)
private def box27689_10_gram72_right : Option (Grid 12) := box27689_10_gram72_rightRows.map Grid.ofRows
private theorem box27689_10_gram72_right_eq : splitChild? row27689Orientation.signs box27689_10_gram72_run0 0 0 1 7 (-35725651873971) true = box27689_10_gram72_right := by decide +kernel

private def box27689_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram72_left.bind (run row27689Orientation.signs 8 0x61a5b3755371a051a18775a381737031))).map Grid.toRows)
private def box27689_10_gram73_run0 : Option (Grid 12) := box27689_10_gram73_run0Rows.map Grid.ofRows
private theorem box27689_10_gram73_run0_eq : (box27689_10_gram72_left.bind (run row27689Orientation.signs 8 0x61a5b3755371a051a18775a381737031)) = box27689_10_gram73_run0 := by decide +kernel

private theorem box27689_10_gram73_run : box27689_10_gram72_left.bind (run row27689Orientation.signs 8 0x61a5b3755371a051a18775a381737031) = box27689_10_gram73_run0 :=
  box27689_10_gram73_run0_eq

private def box27689_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram73_run0 0 0 3 7 (84614898436102) false).map Grid.toRows)
private def box27689_10_gram73_left : Option (Grid 12) := box27689_10_gram73_leftRows.map Grid.ofRows
private theorem box27689_10_gram73_left_eq : splitChild? row27689Orientation.signs box27689_10_gram73_run0 0 0 3 7 (84614898436102) false = box27689_10_gram73_left := by decide +kernel

private def box27689_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram73_run0 0 0 3 7 (84614898436102) true).map Grid.toRows)
private def box27689_10_gram73_right : Option (Grid 12) := box27689_10_gram73_rightRows.map Grid.ofRows
private theorem box27689_10_gram73_right_eq : splitChild? row27689Orientation.signs box27689_10_gram73_run0 0 0 3 7 (84614898436102) true = box27689_10_gram73_right := by decide +kernel

private def box27689_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram73_left.bind (run row27689Orientation.signs 22 0x52b652a3b573a273b5625371b2a852b6b37575a352a3ba73b573b273827332a0a387a273a073537170313270))).map Grid.toRows)
private def box27689_10_gram74_run0 : Option (Grid 12) := box27689_10_gram74_run0Rows.map Grid.ofRows
private theorem box27689_10_gram74_run0_eq : (box27689_10_gram73_left.bind (run row27689Orientation.signs 22 0x52b652a3b573a273b5625371b2a852b6b37575a352a3ba73b573b273827332a0a387a273a073537170313270)) = box27689_10_gram74_run0 := by decide +kernel

private theorem box27689_10_gram74_run : box27689_10_gram73_left.bind (run row27689Orientation.signs 22 0x52b652a3b573a273b5625371b2a852b6b37575a352a3ba73b573b273827332a0a387a273a073537170313270) = box27689_10_gram74_run0 :=
  box27689_10_gram74_run0_eq

def box27689_10_gram74 : Tree 12 := .close 22 0x52b652a3b573a273b5625371b2a852b6b37575a352a3ba73b573b273827332a0a387a273a073537170313270
private theorem box27689_10_gram74_checked : box27689_10_gram74.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram74_run (by decide +kernel)

private def box27689_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram73_right.bind (run row27689Orientation.signs 32 0x60b996b898b690b6b07696a3b0836083a653b3726372b072607286b176b1b781b26186217621984063b9b1769675b375b175617597a395a375a382732173807396719571537176213270a940617575a32173a07370519541503140313270a387b173817350739143537143717031))).map Grid.toRows)
private def box27689_10_gram75_run0 : Option (Grid 12) := box27689_10_gram75_run0Rows.map Grid.ofRows
private theorem box27689_10_gram75_run0_eq : (box27689_10_gram73_right.bind (run row27689Orientation.signs 32 0x60b996b898b690b6b07696a3b0836083a653b3726372b072607286b176b1b781b26186217621984063b9b1769675b375b175617597a395a375a382732173807396719571537176213270a940617575a32173a07370519541503140313270a387b173817350739143537143717031)) = box27689_10_gram75_run0 := by decide +kernel

private def box27689_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram75_run0.bind (run row27689Orientation.signs 23 0x60b996b898b690b6b07696a3b0836083a653b3726372b072607286b176b1b781b26186217621984063b9b1769675))).map Grid.toRows)
private def box27689_10_gram75_run32 : Option (Grid 12) := box27689_10_gram75_run32Rows.map Grid.ofRows
private theorem box27689_10_gram75_run32_eq : (box27689_10_gram75_run0.bind (run row27689Orientation.signs 23 0x60b996b898b690b6b07696a3b0836083a653b3726372b072607286b176b1b781b26186217621984063b9b1769675)) = box27689_10_gram75_run32 := by decide +kernel

private theorem box27689_10_gram75_run : box27689_10_gram73_right.bind (run row27689Orientation.signs 55 0x60b996b898b690b6b07696a3b0836083a653b3726372b072607286b176b1b781b26186217621984063b9b1769675b375b175617597a395a375a382732173807396719571537176213270a940617575a32173a07370519541503140313270a387b173817350739143537143717031) = box27689_10_gram75_run32 :=
  run_from_eq row27689Orientation.signs 32 23 0x60b996b898b690b6b07696a3b0836083a653b3726372b072607286b176b1b781b26186217621984063b9b1769675b375b175617597a395a375a382732173807396719571537176213270a940617575a32173a07370519541503140313270a387b173817350739143537143717031 box27689_10_gram75_run0_eq (box27689_10_gram75_run32_eq)

def box27689_10_gram75 : Tree 12 := .close 55 0x60b996b898b690b6b07696a3b0836083a653b3726372b072607286b176b1b781b26186217621984063b9b1769675b375b175617597a395a375a382732173807396719571537176213270a940617575a32173a07370519541503140313270a387b173817350739143537143717031
private theorem box27689_10_gram75_checked : box27689_10_gram75.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram75_run (by decide +kernel)

def box27689_10_gram73 : Tree 12 := .split 8 0x61a5b3755371a051a18775a381737031 3 7 (84614898436102) box27689_10_gram74 box27689_10_gram75
private theorem box27689_10_gram73_checked : box27689_10_gram73.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram73_run box27689_10_gram73_left_eq box27689_10_gram73_right_eq box27689_10_gram74_checked box27689_10_gram75_checked

private def box27689_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram72_right.bind (run row27689Orientation.signs 2 0x71838174))).map Grid.toRows)
private def box27689_10_gram76_run0 : Option (Grid 12) := box27689_10_gram76_run0Rows.map Grid.ofRows
private theorem box27689_10_gram76_run0_eq : (box27689_10_gram72_right.bind (run row27689Orientation.signs 2 0x71838174)) = box27689_10_gram76_run0 := by decide +kernel

private theorem box27689_10_gram76_run : box27689_10_gram72_right.bind (run row27689Orientation.signs 2 0x71838174) = box27689_10_gram76_run0 :=
  box27689_10_gram76_run0_eq

def box27689_10_gram76 : Tree 12 := .close 2 0x71838174
private theorem box27689_10_gram76_checked : box27689_10_gram76.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram76_run (by decide +kernel)

def box27689_10_gram72 : Tree 12 := .split 8 0x43a7b1939143a47143a7b387a387a187 1 7 (-35725651873971) box27689_10_gram73 box27689_10_gram76
private theorem box27689_10_gram72_checked : box27689_10_gram72.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram72_run box27689_10_gram72_left_eq box27689_10_gram72_right_eq box27689_10_gram73_checked box27689_10_gram76_checked

private def box27689_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram71_right.bind (run row27689Orientation.signs 4 0x54a1a387a1878173))).map Grid.toRows)
private def box27689_10_gram77_run0 : Option (Grid 12) := box27689_10_gram77_run0Rows.map Grid.ofRows
private theorem box27689_10_gram77_run0_eq : (box27689_10_gram71_right.bind (run row27689Orientation.signs 4 0x54a1a387a1878173)) = box27689_10_gram77_run0 := by decide +kernel

private theorem box27689_10_gram77_run : box27689_10_gram71_right.bind (run row27689Orientation.signs 4 0x54a1a387a1878173) = box27689_10_gram77_run0 :=
  box27689_10_gram77_run0_eq

private def box27689_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram77_run0 0 0 1 7 (-35725651873971) false).map Grid.toRows)
private def box27689_10_gram77_left : Option (Grid 12) := box27689_10_gram77_leftRows.map Grid.ofRows
private theorem box27689_10_gram77_left_eq : splitChild? row27689Orientation.signs box27689_10_gram77_run0 0 0 1 7 (-35725651873971) false = box27689_10_gram77_left := by decide +kernel

private def box27689_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram77_run0 0 0 1 7 (-35725651873971) true).map Grid.toRows)
private def box27689_10_gram77_right : Option (Grid 12) := box27689_10_gram77_rightRows.map Grid.ofRows
private theorem box27689_10_gram77_right_eq : splitChild? row27689Orientation.signs box27689_10_gram77_run0 0 0 1 7 (-35725651873971) true = box27689_10_gram77_right := by decide +kernel

private def box27689_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram77_left.bind (run row27689Orientation.signs 29 0xa0515031537175a3b1935371b37575a35371403175a3b57391435371437143a761a575a3a47153713270a187a17575a381735043547143717031))).map Grid.toRows)
private def box27689_10_gram78_run0 : Option (Grid 12) := box27689_10_gram78_run0Rows.map Grid.ofRows
private theorem box27689_10_gram78_run0_eq : (box27689_10_gram77_left.bind (run row27689Orientation.signs 29 0xa0515031537175a3b1935371b37575a35371403175a3b57391435371437143a761a575a3a47153713270a187a17575a381735043547143717031)) = box27689_10_gram78_run0 := by decide +kernel

private theorem box27689_10_gram78_run : box27689_10_gram77_left.bind (run row27689Orientation.signs 29 0xa0515031537175a3b1935371b37575a35371403175a3b57391435371437143a761a575a3a47153713270a187a17575a381735043547143717031) = box27689_10_gram78_run0 :=
  box27689_10_gram78_run0_eq

private def box27689_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram78_run0 0 0 3 7 (107021585650406) false).map Grid.toRows)
private def box27689_10_gram78_left : Option (Grid 12) := box27689_10_gram78_leftRows.map Grid.ofRows
private theorem box27689_10_gram78_left_eq : splitChild? row27689Orientation.signs box27689_10_gram78_run0 0 0 3 7 (107021585650406) false = box27689_10_gram78_left := by decide +kernel

private def box27689_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram78_run0 0 0 3 7 (107021585650406) true).map Grid.toRows)
private def box27689_10_gram78_right : Option (Grid 12) := box27689_10_gram78_rightRows.map Grid.ofRows
private theorem box27689_10_gram78_right_eq : splitChild? row27689Orientation.signs box27689_10_gram78_run0 0 0 3 7 (107021585650406) true = box27689_10_gram78_right := by decide +kernel

private def box27689_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram78_left.bind (run row27689Orientation.signs 27 0xb094b493b083b372b072b781b481b261b176617575a353714031762121803270a387617575a38273b173817380735371437182717031))).map Grid.toRows)
private def box27689_10_gram79_run0 : Option (Grid 12) := box27689_10_gram79_run0Rows.map Grid.ofRows
private theorem box27689_10_gram79_run0_eq : (box27689_10_gram78_left.bind (run row27689Orientation.signs 27 0xb094b493b083b372b072b781b481b261b176617575a353714031762121803270a387617575a38273b173817380735371437182717031)) = box27689_10_gram79_run0 := by decide +kernel

private theorem box27689_10_gram79_run : box27689_10_gram78_left.bind (run row27689Orientation.signs 27 0xb094b493b083b372b072b781b481b261b176617575a353714031762121803270a387617575a38273b173817380735371437182717031) = box27689_10_gram79_run0 :=
  box27689_10_gram79_run0_eq

def box27689_10_gram79 : Tree 12 := .close 27 0xb094b493b083b372b072b781b481b261b176617575a353714031762121803270a387617575a38273b173817380735371437182717031
private theorem box27689_10_gram79_checked : box27689_10_gram79.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram79_run (by decide +kernel)

private def box27689_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram78_right.bind (run row27689Orientation.signs 23 0x85b995b785a7b57697a395a375a3954176212180a9409840a387617575a3857382738073a0435371437182717031))).map Grid.toRows)
private def box27689_10_gram80_run0 : Option (Grid 12) := box27689_10_gram80_run0Rows.map Grid.ofRows
private theorem box27689_10_gram80_run0_eq : (box27689_10_gram78_right.bind (run row27689Orientation.signs 23 0x85b995b785a7b57697a395a375a3954176212180a9409840a387617575a3857382738073a0435371437182717031)) = box27689_10_gram80_run0 := by decide +kernel

private theorem box27689_10_gram80_run : box27689_10_gram78_right.bind (run row27689Orientation.signs 23 0x85b995b785a7b57697a395a375a3954176212180a9409840a387617575a3857382738073a0435371437182717031) = box27689_10_gram80_run0 :=
  box27689_10_gram80_run0_eq

def box27689_10_gram80 : Tree 12 := .close 23 0x85b995b785a7b57697a395a375a3954176212180a9409840a387617575a3857382738073a0435371437182717031
private theorem box27689_10_gram80_checked : box27689_10_gram80.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram80_run (by decide +kernel)

def box27689_10_gram78 : Tree 12 := .split 29 0xa0515031537175a3b1935371b37575a35371403175a3b57391435371437143a761a575a3a47153713270a187a17575a381735043547143717031 3 7 (107021585650406) box27689_10_gram79 box27689_10_gram80
private theorem box27689_10_gram78_checked : box27689_10_gram78.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram78_run box27689_10_gram78_left_eq box27689_10_gram78_right_eq box27689_10_gram79_checked box27689_10_gram80_checked

private def box27689_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram77_right.bind (run row27689Orientation.signs 4 0x8031817480737031))).map Grid.toRows)
private def box27689_10_gram81_run0 : Option (Grid 12) := box27689_10_gram81_run0Rows.map Grid.ofRows
private theorem box27689_10_gram81_run0_eq : (box27689_10_gram77_right.bind (run row27689Orientation.signs 4 0x8031817480737031)) = box27689_10_gram81_run0 := by decide +kernel

private theorem box27689_10_gram81_run : box27689_10_gram77_right.bind (run row27689Orientation.signs 4 0x8031817480737031) = box27689_10_gram81_run0 :=
  box27689_10_gram81_run0_eq

def box27689_10_gram81 : Tree 12 := .close 4 0x8031817480737031
private theorem box27689_10_gram81_checked : box27689_10_gram81.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram81_run (by decide +kernel)

def box27689_10_gram77 : Tree 12 := .split 4 0x54a1a387a1878173 1 7 (-35725651873971) box27689_10_gram78 box27689_10_gram81
private theorem box27689_10_gram77_checked : box27689_10_gram77.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram77_run box27689_10_gram77_left_eq box27689_10_gram77_right_eq box27689_10_gram78_checked box27689_10_gram81_checked

def box27689_10_gram71 : Tree 12 := .split 1 0x7541 3 7 (95818242043254) box27689_10_gram72 box27689_10_gram77
private theorem box27689_10_gram71_checked : box27689_10_gram71.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram71_run box27689_10_gram71_left_eq box27689_10_gram71_right_eq box27689_10_gram72_checked box27689_10_gram77_checked

def box27689_10_gram57 : Tree 12 := .split 0 0x0 1 7 (-47045584883691) box27689_10_gram58 box27689_10_gram71
theorem box27689_10_gram57_checked : box27689_10_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram57_run box27689_10_gram57_left_eq box27689_10_gram57_right_eq box27689_10_gram58_checked box27689_10_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
