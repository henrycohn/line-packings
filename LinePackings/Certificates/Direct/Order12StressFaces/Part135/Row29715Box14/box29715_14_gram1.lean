module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box14.Bounds

/-! # Gram checks for row 29715 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29715_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_14_gram1_run0 : Option (Grid 12) := box29715_14_gram1_run0Rows.map Grid.ofRows
private theorem box29715_14_gram1_run0_eq : (box29715_14_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_14_gram1_run0 := by decide +kernel

private theorem box29715_14_gram1_run : box29715_14_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_14_gram1_run0 :=
  box29715_14_gram1_run0_eq

private def box29715_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram1_run0 0 0 1 2 (83817882427337) false).map Grid.toRows)
private def box29715_14_gram1_left : Option (Grid 12) := box29715_14_gram1_leftRows.map Grid.ofRows
private theorem box29715_14_gram1_left_eq : splitChild? row29715Orientation.signs box29715_14_gram1_run0 0 0 1 2 (83817882427337) false = box29715_14_gram1_left := by decide +kernel

private def box29715_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram1_run0 0 0 1 2 (83817882427337) true).map Grid.toRows)
private def box29715_14_gram1_right : Option (Grid 12) := box29715_14_gram1_rightRows.map Grid.ofRows
private theorem box29715_14_gram1_right_eq : splitChild? row29715Orientation.signs box29715_14_gram1_run0 0 0 1 2 (83817882427337) true = box29715_14_gram1_right := by decide +kernel

private theorem box29715_14_gram2_run : box29715_14_gram1_left.bind (run row29715Orientation.signs 0 0x0) = box29715_14_gram1_left :=
  run_from_zero row29715Orientation.signs 0 box29715_14_gram1_left

private def box29715_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram1_left 0 0 2 4 (-134966372540321) false).map Grid.toRows)
private def box29715_14_gram2_left : Option (Grid 12) := box29715_14_gram2_leftRows.map Grid.ofRows
private theorem box29715_14_gram2_left_eq : splitChild? row29715Orientation.signs box29715_14_gram1_left 0 0 2 4 (-134966372540321) false = box29715_14_gram2_left := by decide +kernel

private def box29715_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram1_left 0 0 2 4 (-134966372540321) true).map Grid.toRows)
private def box29715_14_gram2_right : Option (Grid 12) := box29715_14_gram2_rightRows.map Grid.ofRows
private theorem box29715_14_gram2_right_eq : splitChild? row29715Orientation.signs box29715_14_gram1_left 0 0 2 4 (-134966372540321) true = box29715_14_gram2_right := by decide +kernel

private def box29715_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram2_left.bind (run row29715Orientation.signs 7 0x2154425150216142604250425241))).map Grid.toRows)
private def box29715_14_gram3_run0 : Option (Grid 12) := box29715_14_gram3_run0Rows.map Grid.ofRows
private theorem box29715_14_gram3_run0_eq : (box29715_14_gram2_left.bind (run row29715Orientation.signs 7 0x2154425150216142604250425241)) = box29715_14_gram3_run0 := by decide +kernel

private theorem box29715_14_gram3_run : box29715_14_gram2_left.bind (run row29715Orientation.signs 7 0x2154425150216142604250425241) = box29715_14_gram3_run0 :=
  box29715_14_gram3_run0_eq

private def box29715_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram3_run0 0 0 1 2 (55459764118867) false).map Grid.toRows)
private def box29715_14_gram3_left : Option (Grid 12) := box29715_14_gram3_leftRows.map Grid.ofRows
private theorem box29715_14_gram3_left_eq : splitChild? row29715Orientation.signs box29715_14_gram3_run0 0 0 1 2 (55459764118867) false = box29715_14_gram3_left := by decide +kernel

private def box29715_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram3_run0 0 0 1 2 (55459764118867) true).map Grid.toRows)
private def box29715_14_gram3_right : Option (Grid 12) := box29715_14_gram3_rightRows.map Grid.ofRows
private theorem box29715_14_gram3_right_eq : splitChild? row29715Orientation.signs box29715_14_gram3_run0 0 0 1 2 (55459764118867) true = box29715_14_gram3_right := by decide +kernel

private def box29715_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram3_left.bind (run row29715Orientation.signs 1 0x5241))).map Grid.toRows)
private def box29715_14_gram4_run0 : Option (Grid 12) := box29715_14_gram4_run0Rows.map Grid.ofRows
private theorem box29715_14_gram4_run0_eq : (box29715_14_gram3_left.bind (run row29715Orientation.signs 1 0x5241)) = box29715_14_gram4_run0 := by decide +kernel

private theorem box29715_14_gram4_run : box29715_14_gram3_left.bind (run row29715Orientation.signs 1 0x5241) = box29715_14_gram4_run0 :=
  box29715_14_gram4_run0_eq

private def box29715_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram4_run0 0 0 1 2 (42668068036234) false).map Grid.toRows)
private def box29715_14_gram4_left : Option (Grid 12) := box29715_14_gram4_leftRows.map Grid.ofRows
private theorem box29715_14_gram4_left_eq : splitChild? row29715Orientation.signs box29715_14_gram4_run0 0 0 1 2 (42668068036234) false = box29715_14_gram4_left := by decide +kernel

private def box29715_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram4_run0 0 0 1 2 (42668068036234) true).map Grid.toRows)
private def box29715_14_gram4_right : Option (Grid 12) := box29715_14_gram4_rightRows.map Grid.ofRows
private theorem box29715_14_gram4_right_eq : splitChild? row29715Orientation.signs box29715_14_gram4_run0 0 0 1 2 (42668068036234) true = box29715_14_gram4_right := by decide +kernel

private def box29715_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram4_left.bind (run row29715Orientation.signs 32 0x765373bab891b781b281b82181547152b891852183b975848154b821852183218154852181548521b3658154a9539521852153216310b265b165718285724352874292814251524161203210))).map Grid.toRows)
private def box29715_14_gram5_run0 : Option (Grid 12) := box29715_14_gram5_run0Rows.map Grid.ofRows
private theorem box29715_14_gram5_run0_eq : (box29715_14_gram4_left.bind (run row29715Orientation.signs 32 0x765373bab891b781b281b82181547152b891852183b975848154b821852183218154852181548521b3658154a9539521852153216310b265b165718285724352874292814251524161203210)) = box29715_14_gram5_run0 := by decide +kernel

private def box29715_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram5_run0.bind (run row29715Orientation.signs 6 0x765373bab891b781b281b821))).map Grid.toRows)
private def box29715_14_gram5_run32 : Option (Grid 12) := box29715_14_gram5_run32Rows.map Grid.ofRows
private theorem box29715_14_gram5_run32_eq : (box29715_14_gram5_run0.bind (run row29715Orientation.signs 6 0x765373bab891b781b281b821)) = box29715_14_gram5_run32 := by decide +kernel

private theorem box29715_14_gram5_run : box29715_14_gram4_left.bind (run row29715Orientation.signs 38 0x765373bab891b781b281b82181547152b891852183b975848154b821852183218154852181548521b3658154a9539521852153216310b265b165718285724352874292814251524161203210) = box29715_14_gram5_run32 :=
  run_from_eq row29715Orientation.signs 32 6 0x765373bab891b781b281b82181547152b891852183b975848154b821852183218154852181548521b3658154a9539521852153216310b265b165718285724352874292814251524161203210 box29715_14_gram5_run0_eq (box29715_14_gram5_run32_eq)

private def box29715_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram5_run32 0 0 2 4 (-141969663232040) false).map Grid.toRows)
private def box29715_14_gram5_left : Option (Grid 12) := box29715_14_gram5_leftRows.map Grid.ofRows
private theorem box29715_14_gram5_left_eq : splitChild? row29715Orientation.signs box29715_14_gram5_run32 0 0 2 4 (-141969663232040) false = box29715_14_gram5_left := by decide +kernel

private def box29715_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram5_run32 0 0 2 4 (-141969663232040) true).map Grid.toRows)
private def box29715_14_gram5_right : Option (Grid 12) := box29715_14_gram5_rightRows.map Grid.ofRows
private theorem box29715_14_gram5_right_eq : splitChild? row29715Orientation.signs box29715_14_gram5_run32 0 0 2 4 (-141969663232040) true = box29715_14_gram5_right := by decide +kernel

private def box29715_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram5_left.bind (run row29715Orientation.signs 24 0x73ba73b9b365b78197815321b7a06310b165b06581748154978271828572706250627152874276426142604250425241))).map Grid.toRows)
private def box29715_14_gram6_run0 : Option (Grid 12) := box29715_14_gram6_run0Rows.map Grid.ofRows
private theorem box29715_14_gram6_run0_eq : (box29715_14_gram5_left.bind (run row29715Orientation.signs 24 0x73ba73b9b365b78197815321b7a06310b165b06581748154978271828572706250627152874276426142604250425241)) = box29715_14_gram6_run0 := by decide +kernel

private theorem box29715_14_gram6_run : box29715_14_gram5_left.bind (run row29715Orientation.signs 24 0x73ba73b9b365b78197815321b7a06310b165b06581748154978271828572706250627152874276426142604250425241) = box29715_14_gram6_run0 :=
  box29715_14_gram6_run0_eq

def box29715_14_gram6 : Tree 12 := .close 24 0x73ba73b9b365b78197815321b7a06310b165b06581748154978271828572706250627152874276426142604250425241
private theorem box29715_14_gram6_checked : box29715_14_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram6_run (by decide +kernel)

private def box29715_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram5_right.bind (run row29715Orientation.signs 32 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b36597a37653738271829132b7819781b2819281b82173ba83b963978375327576847584817497a3765373827182867285729132b891b7819781b2819281b821852173ba83b9a975837576847584817497a373827182867285729132b891b7819781b2819281b8218521837576847584817497637382718286728572874276427142))).map Grid.toRows)
private def box29715_14_gram7_run0 : Option (Grid 12) := box29715_14_gram7_run0Rows.map Grid.ofRows
private theorem box29715_14_gram7_run0_eq : (box29715_14_gram5_right.bind (run row29715Orientation.signs 32 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b36597a37653738271829132b7819781b2819281b82173ba83b963978375327576847584817497a3765373827182867285729132b891b7819781b2819281b821852173ba83b9a975837576847584817497a373827182867285729132b891b7819781b2819281b8218521837576847584817497637382718286728572874276427142)) = box29715_14_gram7_run0 := by decide +kernel

private def box29715_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram7_run0.bind (run row29715Orientation.signs 32 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b36597a37653738271829132b7819781b2819281b82173ba83b963978375327576847584817497a3765373827182867285729132b891b7819781b2819281b8218521))).map Grid.toRows)
private def box29715_14_gram7_run32 : Option (Grid 12) := box29715_14_gram7_run32Rows.map Grid.ofRows
private theorem box29715_14_gram7_run32_eq : (box29715_14_gram7_run0.bind (run row29715Orientation.signs 32 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b36597a37653738271829132b7819781b2819281b82173ba83b963978375327576847584817497a3765373827182867285729132b891b7819781b2819281b8218521)) = box29715_14_gram7_run32 := by decide +kernel

private def box29715_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram7_run32.bind (run row29715Orientation.signs 32 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b365))).map Grid.toRows)
private def box29715_14_gram7_run64 : Option (Grid 12) := box29715_14_gram7_run64Rows.map Grid.ofRows
private theorem box29715_14_gram7_run64_eq : (box29715_14_gram7_run32.bind (run row29715Orientation.signs 32 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b365)) = box29715_14_gram7_run64 := by decide +kernel

private def box29715_14_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram7_run64.bind (run row29715Orientation.signs 26 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275))).map Grid.toRows)
private def box29715_14_gram7_run96 : Option (Grid 12) := box29715_14_gram7_run96Rows.map Grid.ofRows
private theorem box29715_14_gram7_run96_eq : (box29715_14_gram7_run64.bind (run row29715Orientation.signs 26 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275)) = box29715_14_gram7_run96 := by decide +kernel

private theorem box29715_14_gram7_run : box29715_14_gram5_right.bind (run row29715Orientation.signs 122 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b36597a37653738271829132b7819781b2819281b82173ba83b963978375327576847584817497a3765373827182867285729132b891b7819781b2819281b821852173ba83b9a975837576847584817497a373827182867285729132b891b7819781b2819281b8218521837576847584817497637382718286728572874276427142) = box29715_14_gram7_run96 :=
  run_from_eq row29715Orientation.signs 32 90 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b36597a37653738271829132b7819781b2819281b82173ba83b963978375327576847584817497a3765373827182867285729132b891b7819781b2819281b821852173ba83b9a975837576847584817497a373827182867285729132b891b7819781b2819281b8218521837576847584817497637382718286728572874276427142 box29715_14_gram7_run0_eq (run_from_eq row29715Orientation.signs 32 58 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b36597a37653738271829132b7819781b2819281b82173ba83b963978375327576847584817497a3765373827182867285729132b891b7819781b2819281b8218521 box29715_14_gram7_run32_eq (run_from_eq row29715Orientation.signs 32 26 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b365 box29715_14_gram7_run64_eq (box29715_14_gram7_run96_eq)))

def box29715_14_gram7 : Tree 12 := .close 122 0x8273874373824382837243728732437073ba839696b53275b365b793957397637382867270629781952173ba83b9639783753275b36597a3b79376537382913297819281b82173ba83b9639783753275b365758497a3b793765373829132b29197819281b821852173ba83b9639783753275b36597a37653738271829132b7819781b2819281b82173ba83b963978375327576847584817497a3765373827182867285729132b891b7819781b2819281b821852173ba83b9a975837576847584817497a373827182867285729132b891b7819781b2819281b8218521837576847584817497637382718286728572874276427142
private theorem box29715_14_gram7_checked : box29715_14_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram7_run (by decide +kernel)

def box29715_14_gram5 : Tree 12 := .split 38 0x765373bab891b781b281b82181547152b891852183b975848154b821852183218154852181548521b3658154a9539521852153216310b265b165718285724352874292814251524161203210 2 4 (-141969663232040) box29715_14_gram6 box29715_14_gram7
private theorem box29715_14_gram5_checked : box29715_14_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram5_run box29715_14_gram5_left_eq box29715_14_gram5_right_eq box29715_14_gram6_checked box29715_14_gram7_checked

private def box29715_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram4_right.bind (run row29715Orientation.signs 7 0x42a7a453a2534352532143213210))).map Grid.toRows)
private def box29715_14_gram8_run0 : Option (Grid 12) := box29715_14_gram8_run0Rows.map Grid.ofRows
private theorem box29715_14_gram8_run0_eq : (box29715_14_gram4_right.bind (run row29715Orientation.signs 7 0x42a7a453a2534352532143213210)) = box29715_14_gram8_run0 := by decide +kernel

private theorem box29715_14_gram8_run : box29715_14_gram4_right.bind (run row29715Orientation.signs 7 0x42a7a453a2534352532143213210) = box29715_14_gram8_run0 :=
  box29715_14_gram8_run0_eq

def box29715_14_gram8 : Tree 12 := .close 7 0x42a7a453a2534352532143213210
private theorem box29715_14_gram8_checked : box29715_14_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram8_run (by decide +kernel)

def box29715_14_gram4 : Tree 12 := .split 1 0x5241 1 2 (42668068036234) box29715_14_gram5 box29715_14_gram8
private theorem box29715_14_gram4_checked : box29715_14_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram4_run box29715_14_gram4_left_eq box29715_14_gram4_right_eq box29715_14_gram5_checked box29715_14_gram8_checked

private def box29715_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram3_right.bind (run row29715Orientation.signs 2 0x54215210))).map Grid.toRows)
private def box29715_14_gram9_run0 : Option (Grid 12) := box29715_14_gram9_run0Rows.map Grid.ofRows
private theorem box29715_14_gram9_run0_eq : (box29715_14_gram3_right.bind (run row29715Orientation.signs 2 0x54215210)) = box29715_14_gram9_run0 := by decide +kernel

private theorem box29715_14_gram9_run : box29715_14_gram3_right.bind (run row29715Orientation.signs 2 0x54215210) = box29715_14_gram9_run0 :=
  box29715_14_gram9_run0_eq

def box29715_14_gram9 : Tree 12 := .close 2 0x54215210
private theorem box29715_14_gram9_checked : box29715_14_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram9_run (by decide +kernel)

def box29715_14_gram3 : Tree 12 := .split 7 0x2154425150216142604250425241 1 2 (55459764118867) box29715_14_gram4 box29715_14_gram9
private theorem box29715_14_gram3_checked : box29715_14_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram3_run box29715_14_gram3_left_eq box29715_14_gram3_right_eq box29715_14_gram4_checked box29715_14_gram9_checked

private theorem box29715_14_gram10_run : box29715_14_gram2_right.bind (run row29715Orientation.signs 0 0x0) = box29715_14_gram2_right :=
  run_from_zero row29715Orientation.signs 0 box29715_14_gram2_right

private def box29715_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram2_right 0 0 1 2 (56847127190469) false).map Grid.toRows)
private def box29715_14_gram10_left : Option (Grid 12) := box29715_14_gram10_leftRows.map Grid.ofRows
private theorem box29715_14_gram10_left_eq : splitChild? row29715Orientation.signs box29715_14_gram2_right 0 0 1 2 (56847127190469) false = box29715_14_gram10_left := by decide +kernel

private def box29715_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram2_right 0 0 1 2 (56847127190469) true).map Grid.toRows)
private def box29715_14_gram10_right : Option (Grid 12) := box29715_14_gram10_rightRows.map Grid.ofRows
private theorem box29715_14_gram10_right_eq : splitChild? row29715Orientation.signs box29715_14_gram2_right 0 0 1 2 (56847127190469) true = box29715_14_gram10_right := by decide +kernel

private theorem box29715_14_gram11_run : box29715_14_gram10_left.bind (run row29715Orientation.signs 0 0x0) = box29715_14_gram10_left :=
  run_from_zero row29715Orientation.signs 0 box29715_14_gram10_left

private def box29715_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram10_left 0 0 2 4 (-121351598240241) false).map Grid.toRows)
private def box29715_14_gram11_left : Option (Grid 12) := box29715_14_gram11_leftRows.map Grid.ofRows
private theorem box29715_14_gram11_left_eq : splitChild? row29715Orientation.signs box29715_14_gram10_left 0 0 2 4 (-121351598240241) false = box29715_14_gram11_left := by decide +kernel

private def box29715_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram10_left 0 0 2 4 (-121351598240241) true).map Grid.toRows)
private def box29715_14_gram11_right : Option (Grid 12) := box29715_14_gram11_rightRows.map Grid.ofRows
private theorem box29715_14_gram11_right_eq : splitChild? row29715Orientation.signs box29715_14_gram10_left 0 0 2 4 (-121351598240241) true = box29715_14_gram11_right := by decide +kernel

private def box29715_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram11_left.bind (run row29715Orientation.signs 3 0x874261426042))).map Grid.toRows)
private def box29715_14_gram12_run0 : Option (Grid 12) := box29715_14_gram12_run0Rows.map Grid.ofRows
private theorem box29715_14_gram12_run0_eq : (box29715_14_gram11_left.bind (run row29715Orientation.signs 3 0x874261426042)) = box29715_14_gram12_run0 := by decide +kernel

private theorem box29715_14_gram12_run : box29715_14_gram11_left.bind (run row29715Orientation.signs 3 0x874261426042) = box29715_14_gram12_run0 :=
  box29715_14_gram12_run0_eq

private def box29715_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram12_run0 0 0 1 2 (43361749572035) false).map Grid.toRows)
private def box29715_14_gram12_left : Option (Grid 12) := box29715_14_gram12_leftRows.map Grid.ofRows
private theorem box29715_14_gram12_left_eq : splitChild? row29715Orientation.signs box29715_14_gram12_run0 0 0 1 2 (43361749572035) false = box29715_14_gram12_left := by decide +kernel

private def box29715_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram12_run0 0 0 1 2 (43361749572035) true).map Grid.toRows)
private def box29715_14_gram12_right : Option (Grid 12) := box29715_14_gram12_rightRows.map Grid.ofRows
private theorem box29715_14_gram12_right_eq : splitChild? row29715Orientation.signs box29715_14_gram12_run0 0 0 1 2 (43361749572035) true = box29715_14_gram12_right := by decide +kernel

private def box29715_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram12_left.bind (run row29715Orientation.signs 16 0x81747182913292818174718281747182b1658174718243528142524161203210))).map Grid.toRows)
private def box29715_14_gram13_run0 : Option (Grid 12) := box29715_14_gram13_run0Rows.map Grid.ofRows
private theorem box29715_14_gram13_run0_eq : (box29715_14_gram12_left.bind (run row29715Orientation.signs 16 0x81747182913292818174718281747182b1658174718243528142524161203210)) = box29715_14_gram13_run0 := by decide +kernel

private theorem box29715_14_gram13_run : box29715_14_gram12_left.bind (run row29715Orientation.signs 16 0x81747182913292818174718281747182b1658174718243528142524161203210) = box29715_14_gram13_run0 :=
  box29715_14_gram13_run0_eq

private def box29715_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram13_run0 0 0 2 4 (-128158985390281) false).map Grid.toRows)
private def box29715_14_gram13_left : Option (Grid 12) := box29715_14_gram13_leftRows.map Grid.ofRows
private theorem box29715_14_gram13_left_eq : splitChild? row29715Orientation.signs box29715_14_gram13_run0 0 0 2 4 (-128158985390281) false = box29715_14_gram13_left := by decide +kernel

private def box29715_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram13_run0 0 0 2 4 (-128158985390281) true).map Grid.toRows)
private def box29715_14_gram13_right : Option (Grid 12) := box29715_14_gram13_rightRows.map Grid.ofRows
private theorem box29715_14_gram13_right_eq : splitChild? row29715Orientation.signs box29715_14_gram13_run0 0 0 2 4 (-128158985390281) true = box29715_14_gram13_right := by decide +kernel

private def box29715_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram13_left.bind (run row29715Orientation.signs 12 0x71829132b8919281b1658174874271426142913292815241))).map Grid.toRows)
private def box29715_14_gram14_run0 : Option (Grid 12) := box29715_14_gram14_run0Rows.map Grid.ofRows
private theorem box29715_14_gram14_run0_eq : (box29715_14_gram13_left.bind (run row29715Orientation.signs 12 0x71829132b8919281b1658174874271426142913292815241)) = box29715_14_gram14_run0 := by decide +kernel

private theorem box29715_14_gram14_run : box29715_14_gram13_left.bind (run row29715Orientation.signs 12 0x71829132b8919281b1658174874271426142913292815241) = box29715_14_gram14_run0 :=
  box29715_14_gram14_run0_eq

private def box29715_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram14_run0 0 0 1 2 (36619060762818) false).map Grid.toRows)
private def box29715_14_gram14_left : Option (Grid 12) := box29715_14_gram14_leftRows.map Grid.ofRows
private theorem box29715_14_gram14_left_eq : splitChild? row29715Orientation.signs box29715_14_gram14_run0 0 0 1 2 (36619060762818) false = box29715_14_gram14_left := by decide +kernel

private def box29715_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram14_run0 0 0 1 2 (36619060762818) true).map Grid.toRows)
private def box29715_14_gram14_right : Option (Grid 12) := box29715_14_gram14_rightRows.map Grid.ofRows
private theorem box29715_14_gram14_right_eq : splitChild? row29715Orientation.signs box29715_14_gram14_run0 0 0 1 2 (36619060762818) true = box29715_14_gram14_right := by decide +kernel

private def box29715_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram14_left.bind (run row29715Orientation.signs 13 0xb562b2919281b265b16581746192714291329281524161203210))).map Grid.toRows)
private def box29715_14_gram15_run0 : Option (Grid 12) := box29715_14_gram15_run0Rows.map Grid.ofRows
private theorem box29715_14_gram15_run0_eq : (box29715_14_gram14_left.bind (run row29715Orientation.signs 13 0xb562b2919281b265b16581746192714291329281524161203210)) = box29715_14_gram15_run0 := by decide +kernel

private theorem box29715_14_gram15_run : box29715_14_gram14_left.bind (run row29715Orientation.signs 13 0xb562b2919281b265b16581746192714291329281524161203210) = box29715_14_gram15_run0 :=
  box29715_14_gram15_run0_eq

def box29715_14_gram15 : Tree 12 := .close 13 0xb562b2919281b265b16581746192714291329281524161203210
private theorem box29715_14_gram15_checked : box29715_14_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram15_run (by decide +kernel)

private def box29715_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram14_right.bind (run row29715Orientation.signs 11 0x437273bab36563926342b78192815321432163203210))).map Grid.toRows)
private def box29715_14_gram16_run0 : Option (Grid 12) := box29715_14_gram16_run0Rows.map Grid.ofRows
private theorem box29715_14_gram16_run0_eq : (box29715_14_gram14_right.bind (run row29715Orientation.signs 11 0x437273bab36563926342b78192815321432163203210)) = box29715_14_gram16_run0 := by decide +kernel

private theorem box29715_14_gram16_run : box29715_14_gram14_right.bind (run row29715Orientation.signs 11 0x437273bab36563926342b78192815321432163203210) = box29715_14_gram16_run0 :=
  box29715_14_gram16_run0_eq

def box29715_14_gram16 : Tree 12 := .close 11 0x437273bab36563926342b78192815321432163203210
private theorem box29715_14_gram16_checked : box29715_14_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram16_run (by decide +kernel)

def box29715_14_gram14 : Tree 12 := .split 12 0x71829132b8919281b1658174874271426142913292815241 1 2 (36619060762818) box29715_14_gram15 box29715_14_gram16
private theorem box29715_14_gram14_checked : box29715_14_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram14_run box29715_14_gram14_left_eq box29715_14_gram14_right_eq box29715_14_gram15_checked box29715_14_gram16_checked

private def box29715_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram13_right.bind (run row29715Orientation.signs 30 0x21b9b265b152913292b1b281928152b6b265b16561929132b891b291928152b6b1658174619271829132b2919281b265817487427142913292815241))).map Grid.toRows)
private def box29715_14_gram17_run0 : Option (Grid 12) := box29715_14_gram17_run0Rows.map Grid.ofRows
private theorem box29715_14_gram17_run0_eq : (box29715_14_gram13_right.bind (run row29715Orientation.signs 30 0x21b9b265b152913292b1b281928152b6b265b16561929132b891b291928152b6b1658174619271829132b2919281b265817487427142913292815241)) = box29715_14_gram17_run0 := by decide +kernel

private theorem box29715_14_gram17_run : box29715_14_gram13_right.bind (run row29715Orientation.signs 30 0x21b9b265b152913292b1b281928152b6b265b16561929132b891b291928152b6b1658174619271829132b2919281b265817487427142913292815241) = box29715_14_gram17_run0 :=
  box29715_14_gram17_run0_eq

def box29715_14_gram17 : Tree 12 := .close 30 0x21b9b265b152913292b1b281928152b6b265b16561929132b891b291928152b6b1658174619271829132b2919281b265817487427142913292815241
private theorem box29715_14_gram17_checked : box29715_14_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram17_run (by decide +kernel)

def box29715_14_gram13 : Tree 12 := .split 16 0x81747182913292818174718281747182b1658174718243528142524161203210 2 4 (-128158985390281) box29715_14_gram14 box29715_14_gram17
private theorem box29715_14_gram13_checked : box29715_14_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram13_run box29715_14_gram13_left_eq box29715_14_gram13_right_eq box29715_14_gram14_checked box29715_14_gram17_checked

private def box29715_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram12_right.bind (run row29715Orientation.signs 14 0x952173a5758492818521832181747142532143527152524163203210))).map Grid.toRows)
private def box29715_14_gram18_run0 : Option (Grid 12) := box29715_14_gram18_run0Rows.map Grid.ofRows
private theorem box29715_14_gram18_run0_eq : (box29715_14_gram12_right.bind (run row29715Orientation.signs 14 0x952173a5758492818521832181747142532143527152524163203210)) = box29715_14_gram18_run0 := by decide +kernel

private theorem box29715_14_gram18_run : box29715_14_gram12_right.bind (run row29715Orientation.signs 14 0x952173a5758492818521832181747142532143527152524163203210) = box29715_14_gram18_run0 :=
  box29715_14_gram18_run0_eq

private def box29715_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram18_run0 0 0 2 4 (-128158985390281) false).map Grid.toRows)
private def box29715_14_gram18_left : Option (Grid 12) := box29715_14_gram18_leftRows.map Grid.ofRows
private theorem box29715_14_gram18_left_eq : splitChild? row29715Orientation.signs box29715_14_gram18_run0 0 0 2 4 (-128158985390281) false = box29715_14_gram18_left := by decide +kernel

private def box29715_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram18_run0 0 0 2 4 (-128158985390281) true).map Grid.toRows)
private def box29715_14_gram18_right : Option (Grid 12) := box29715_14_gram18_rightRows.map Grid.ofRows
private theorem box29715_14_gram18_right_eq : splitChild? row29715Orientation.signs box29715_14_gram18_run0 0 0 2 4 (-128158985390281) true = box29715_14_gram18_right := by decide +kernel

private def box29715_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram18_left.bind (run row29715Orientation.signs 12 0xa75375417341432132102174715475a37382718283728742))).map Grid.toRows)
private def box29715_14_gram19_run0 : Option (Grid 12) := box29715_14_gram19_run0Rows.map Grid.ofRows
private theorem box29715_14_gram19_run0_eq : (box29715_14_gram18_left.bind (run row29715Orientation.signs 12 0xa75375417341432132102174715475a37382718283728742)) = box29715_14_gram19_run0 := by decide +kernel

private theorem box29715_14_gram19_run : box29715_14_gram18_left.bind (run row29715Orientation.signs 12 0xa75375417341432132102174715475a37382718283728742) = box29715_14_gram19_run0 :=
  box29715_14_gram19_run0_eq

def box29715_14_gram19 : Tree 12 := .close 12 0xa75375417341432132102174715475a37382718283728742
private theorem box29715_14_gram19_checked : box29715_14_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram19_run (by decide +kernel)

private def box29715_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram18_right.bind (run row29715Orientation.signs 26 0xb3a9a9b5b3a5b365a973a5739532a98197819281a8717541634073a5a17575848174715475a3a173978273827182874281424321))).map Grid.toRows)
private def box29715_14_gram20_run0 : Option (Grid 12) := box29715_14_gram20_run0Rows.map Grid.ofRows
private theorem box29715_14_gram20_run0_eq : (box29715_14_gram18_right.bind (run row29715Orientation.signs 26 0xb3a9a9b5b3a5b365a973a5739532a98197819281a8717541634073a5a17575848174715475a3a173978273827182874281424321)) = box29715_14_gram20_run0 := by decide +kernel

private theorem box29715_14_gram20_run : box29715_14_gram18_right.bind (run row29715Orientation.signs 26 0xb3a9a9b5b3a5b365a973a5739532a98197819281a8717541634073a5a17575848174715475a3a173978273827182874281424321) = box29715_14_gram20_run0 :=
  box29715_14_gram20_run0_eq

def box29715_14_gram20 : Tree 12 := .close 26 0xb3a9a9b5b3a5b365a973a5739532a98197819281a8717541634073a5a17575848174715475a3a173978273827182874281424321
private theorem box29715_14_gram20_checked : box29715_14_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram20_run (by decide +kernel)

def box29715_14_gram18 : Tree 12 := .split 14 0x952173a5758492818521832181747142532143527152524163203210 2 4 (-128158985390281) box29715_14_gram19 box29715_14_gram20
private theorem box29715_14_gram18_checked : box29715_14_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram18_run box29715_14_gram18_left_eq box29715_14_gram18_right_eq box29715_14_gram19_checked box29715_14_gram20_checked

def box29715_14_gram12 : Tree 12 := .split 3 0x874261426042 1 2 (43361749572035) box29715_14_gram13 box29715_14_gram18
private theorem box29715_14_gram12_checked : box29715_14_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram12_run box29715_14_gram12_left_eq box29715_14_gram12_right_eq box29715_14_gram13_checked box29715_14_gram18_checked

private def box29715_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram11_right.bind (run row29715Orientation.signs 14 0x81747182b89181747182817471828174718271428174718287426042))).map Grid.toRows)
private def box29715_14_gram21_run0 : Option (Grid 12) := box29715_14_gram21_run0Rows.map Grid.ofRows
private theorem box29715_14_gram21_run0_eq : (box29715_14_gram11_right.bind (run row29715Orientation.signs 14 0x81747182b89181747182817471828174718271428174718287426042)) = box29715_14_gram21_run0 := by decide +kernel

private theorem box29715_14_gram21_run : box29715_14_gram11_right.bind (run row29715Orientation.signs 14 0x81747182b89181747182817471828174718271428174718287426042) = box29715_14_gram21_run0 :=
  box29715_14_gram21_run0_eq

private def box29715_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram21_run0 0 0 1 2 (43361749572035) false).map Grid.toRows)
private def box29715_14_gram21_left : Option (Grid 12) := box29715_14_gram21_leftRows.map Grid.ofRows
private theorem box29715_14_gram21_left_eq : splitChild? row29715Orientation.signs box29715_14_gram21_run0 0 0 1 2 (43361749572035) false = box29715_14_gram21_left := by decide +kernel

private def box29715_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram21_run0 0 0 1 2 (43361749572035) true).map Grid.toRows)
private def box29715_14_gram21_right : Option (Grid 12) := box29715_14_gram21_rightRows.map Grid.ofRows
private theorem box29715_14_gram21_right_eq : splitChild? row29715Orientation.signs box29715_14_gram21_run0 0 0 1 2 (43361749572035) true = box29715_14_gram21_right := by decide +kernel

private def box29715_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram21_left.bind (run row29715Orientation.signs 32 0x9152913292b1b2919281328183b9b19852b6b265b165817495b291b261927182b1526152913292b1b2919281b821b32152b6b265b16581746192718261529132b2819281524195213210))).map Grid.toRows)
private def box29715_14_gram22_run0 : Option (Grid 12) := box29715_14_gram22_run0Rows.map Grid.ofRows
private theorem box29715_14_gram22_run0_eq : (box29715_14_gram21_left.bind (run row29715Orientation.signs 32 0x9152913292b1b2919281328183b9b19852b6b265b165817495b291b261927182b1526152913292b1b2919281b821b32152b6b265b16581746192718261529132b2819281524195213210)) = box29715_14_gram22_run0 := by decide +kernel

private def box29715_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram22_run0.bind (run row29715Orientation.signs 5 0x9152913292b1b2919281))).map Grid.toRows)
private def box29715_14_gram22_run32 : Option (Grid 12) := box29715_14_gram22_run32Rows.map Grid.ofRows
private theorem box29715_14_gram22_run32_eq : (box29715_14_gram22_run0.bind (run row29715Orientation.signs 5 0x9152913292b1b2919281)) = box29715_14_gram22_run32 := by decide +kernel

private theorem box29715_14_gram22_run : box29715_14_gram21_left.bind (run row29715Orientation.signs 37 0x9152913292b1b2919281328183b9b19852b6b265b165817495b291b261927182b1526152913292b1b2919281b821b32152b6b265b16581746192718261529132b2819281524195213210) = box29715_14_gram22_run32 :=
  run_from_eq row29715Orientation.signs 32 5 0x9152913292b1b2919281328183b9b19852b6b265b165817495b291b261927182b1526152913292b1b2919281b821b32152b6b265b16581746192718261529132b2819281524195213210 box29715_14_gram22_run0_eq (box29715_14_gram22_run32_eq)

def box29715_14_gram22 : Tree 12 := .close 37 0x9152913292b1b2919281328183b9b19852b6b265b165817495b291b261927182b1526152913292b1b2919281b821b32152b6b265b16581746192718261529132b2819281524195213210
private theorem box29715_14_gram22_checked : box29715_14_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram22_run (by decide +kernel)

private def box29715_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram21_right.bind (run row29715Orientation.signs 32 0xa2b6a6b5a2757584a573a6b27352b291928185215321a64052b673a5a275b265b1657584a043619261529132b2919281852153214021a47052b6b165619270829132b2919281405180215021b26561529132803292815241832143213210))).map Grid.toRows)
private def box29715_14_gram23_run0 : Option (Grid 12) := box29715_14_gram23_run0Rows.map Grid.ofRows
private theorem box29715_14_gram23_run0_eq : (box29715_14_gram21_right.bind (run row29715Orientation.signs 32 0xa2b6a6b5a2757584a573a6b27352b291928185215321a64052b673a5a275b265b1657584a043619261529132b2919281852153214021a47052b6b165619270829132b2919281405180215021b26561529132803292815241832143213210)) = box29715_14_gram23_run0 := by decide +kernel

private def box29715_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram23_run0.bind (run row29715Orientation.signs 15 0xa2b6a6b5a2757584a573a6b27352b291928185215321a64052b673a5a275))).map Grid.toRows)
private def box29715_14_gram23_run32 : Option (Grid 12) := box29715_14_gram23_run32Rows.map Grid.ofRows
private theorem box29715_14_gram23_run32_eq : (box29715_14_gram23_run0.bind (run row29715Orientation.signs 15 0xa2b6a6b5a2757584a573a6b27352b291928185215321a64052b673a5a275)) = box29715_14_gram23_run32 := by decide +kernel

private theorem box29715_14_gram23_run : box29715_14_gram21_right.bind (run row29715Orientation.signs 47 0xa2b6a6b5a2757584a573a6b27352b291928185215321a64052b673a5a275b265b1657584a043619261529132b2919281852153214021a47052b6b165619270829132b2919281405180215021b26561529132803292815241832143213210) = box29715_14_gram23_run32 :=
  run_from_eq row29715Orientation.signs 32 15 0xa2b6a6b5a2757584a573a6b27352b291928185215321a64052b673a5a275b265b1657584a043619261529132b2919281852153214021a47052b6b165619270829132b2919281405180215021b26561529132803292815241832143213210 box29715_14_gram23_run0_eq (box29715_14_gram23_run32_eq)

def box29715_14_gram23 : Tree 12 := .close 47 0xa2b6a6b5a2757584a573a6b27352b291928185215321a64052b673a5a275b265b1657584a043619261529132b2919281852153214021a47052b6b165619270829132b2919281405180215021b26561529132803292815241832143213210
private theorem box29715_14_gram23_checked : box29715_14_gram23.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram23_run (by decide +kernel)

def box29715_14_gram21 : Tree 12 := .split 14 0x81747182b89181747182817471828174718271428174718287426042 1 2 (43361749572035) box29715_14_gram22 box29715_14_gram23
private theorem box29715_14_gram21_checked : box29715_14_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram21_run box29715_14_gram21_left_eq box29715_14_gram21_right_eq box29715_14_gram22_checked box29715_14_gram23_checked

def box29715_14_gram11 : Tree 12 := .split 0 0x0 2 4 (-121351598240241) box29715_14_gram12 box29715_14_gram21
private theorem box29715_14_gram11_checked : box29715_14_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram11_run box29715_14_gram11_left_eq box29715_14_gram11_right_eq box29715_14_gram12_checked box29715_14_gram21_checked

private def box29715_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram10_right.bind (run row29715Orientation.signs 4 0x5321524183213210))).map Grid.toRows)
private def box29715_14_gram24_run0 : Option (Grid 12) := box29715_14_gram24_run0Rows.map Grid.ofRows
private theorem box29715_14_gram24_run0_eq : (box29715_14_gram10_right.bind (run row29715Orientation.signs 4 0x5321524183213210)) = box29715_14_gram24_run0 := by decide +kernel

private theorem box29715_14_gram24_run : box29715_14_gram10_right.bind (run row29715Orientation.signs 4 0x5321524183213210) = box29715_14_gram24_run0 :=
  box29715_14_gram24_run0_eq

private def box29715_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram24_run0 0 0 2 4 (-121351598240241) false).map Grid.toRows)
private def box29715_14_gram24_left : Option (Grid 12) := box29715_14_gram24_leftRows.map Grid.ofRows
private theorem box29715_14_gram24_left_eq : splitChild? row29715Orientation.signs box29715_14_gram24_run0 0 0 2 4 (-121351598240241) false = box29715_14_gram24_left := by decide +kernel

private def box29715_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram24_run0 0 0 2 4 (-121351598240241) true).map Grid.toRows)
private def box29715_14_gram24_right : Option (Grid 12) := box29715_14_gram24_rightRows.map Grid.ofRows
private theorem box29715_14_gram24_right_eq : splitChild? row29715Orientation.signs box29715_14_gram24_run0 0 0 2 4 (-121351598240241) true = box29715_14_gram24_right := by decide +kernel

private def box29715_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram24_left.bind (run row29715Orientation.signs 12 0x5174715475a353217185857475a373827182857287425241))).map Grid.toRows)
private def box29715_14_gram25_run0 : Option (Grid 12) := box29715_14_gram25_run0Rows.map Grid.ofRows
private theorem box29715_14_gram25_run0_eq : (box29715_14_gram24_left.bind (run row29715Orientation.signs 12 0x5174715475a353217185857475a373827182857287425241)) = box29715_14_gram25_run0 := by decide +kernel

private theorem box29715_14_gram25_run : box29715_14_gram24_left.bind (run row29715Orientation.signs 12 0x5174715475a353217185857475a373827182857287425241) = box29715_14_gram25_run0 :=
  box29715_14_gram25_run0_eq

def box29715_14_gram25 : Tree 12 := .close 12 0x5174715475a353217185857475a373827182857287425241
private theorem box29715_14_gram25_checked : box29715_14_gram25.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram25_run (by decide +kernel)

private def box29715_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram24_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_14_gram26_run0 : Option (Grid 12) := box29715_14_gram26_run0Rows.map Grid.ofRows
private theorem box29715_14_gram26_run0_eq : (box29715_14_gram24_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_14_gram26_run0 := by decide +kernel

private theorem box29715_14_gram26_run : box29715_14_gram24_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_14_gram26_run0 :=
  box29715_14_gram26_run0_eq

private def box29715_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram26_run0 0 0 1 2 (70332504808903) false).map Grid.toRows)
private def box29715_14_gram26_left : Option (Grid 12) := box29715_14_gram26_leftRows.map Grid.ofRows
private theorem box29715_14_gram26_left_eq : splitChild? row29715Orientation.signs box29715_14_gram26_run0 0 0 1 2 (70332504808903) false = box29715_14_gram26_left := by decide +kernel

private def box29715_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram26_run0 0 0 1 2 (70332504808903) true).map Grid.toRows)
private def box29715_14_gram26_right : Option (Grid 12) := box29715_14_gram26_rightRows.map Grid.ofRows
private theorem box29715_14_gram26_right_eq : splitChild? row29715Orientation.signs box29715_14_gram26_run0 0 0 1 2 (70332504808903) true = box29715_14_gram26_right := by decide +kernel

private def box29715_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram26_left.bind (run row29715Orientation.signs 9 0x2174715475a3738271828142832153213210))).map Grid.toRows)
private def box29715_14_gram27_run0 : Option (Grid 12) := box29715_14_gram27_run0Rows.map Grid.ofRows
private theorem box29715_14_gram27_run0_eq : (box29715_14_gram26_left.bind (run row29715Orientation.signs 9 0x2174715475a3738271828142832153213210)) = box29715_14_gram27_run0 := by decide +kernel

private theorem box29715_14_gram27_run : box29715_14_gram26_left.bind (run row29715Orientation.signs 9 0x2174715475a3738271828142832153213210) = box29715_14_gram27_run0 :=
  box29715_14_gram27_run0_eq

def box29715_14_gram27 : Tree 12 := .close 9 0x2174715475a3738271828142832153213210
private theorem box29715_14_gram27_checked : box29715_14_gram27.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram27_run (by decide +kernel)

private def box29715_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram26_right.bind (run row29715Orientation.signs 11 0x705475a3738270828032403183215321432150213210))).map Grid.toRows)
private def box29715_14_gram28_run0 : Option (Grid 12) := box29715_14_gram28_run0Rows.map Grid.ofRows
private theorem box29715_14_gram28_run0_eq : (box29715_14_gram26_right.bind (run row29715Orientation.signs 11 0x705475a3738270828032403183215321432150213210)) = box29715_14_gram28_run0 := by decide +kernel

private theorem box29715_14_gram28_run : box29715_14_gram26_right.bind (run row29715Orientation.signs 11 0x705475a3738270828032403183215321432150213210) = box29715_14_gram28_run0 :=
  box29715_14_gram28_run0_eq

def box29715_14_gram28 : Tree 12 := .close 11 0x705475a3738270828032403183215321432150213210
private theorem box29715_14_gram28_checked : box29715_14_gram28.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram28_run (by decide +kernel)

def box29715_14_gram26 : Tree 12 := .split 1 0x8742 1 2 (70332504808903) box29715_14_gram27 box29715_14_gram28
private theorem box29715_14_gram26_checked : box29715_14_gram26.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram26_run box29715_14_gram26_left_eq box29715_14_gram26_right_eq box29715_14_gram27_checked box29715_14_gram28_checked

def box29715_14_gram24 : Tree 12 := .split 4 0x5321524183213210 2 4 (-121351598240241) box29715_14_gram25 box29715_14_gram26
private theorem box29715_14_gram24_checked : box29715_14_gram24.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram24_run box29715_14_gram24_left_eq box29715_14_gram24_right_eq box29715_14_gram25_checked box29715_14_gram26_checked

def box29715_14_gram10 : Tree 12 := .split 0 0x0 1 2 (56847127190469) box29715_14_gram11 box29715_14_gram24
private theorem box29715_14_gram10_checked : box29715_14_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram10_run box29715_14_gram10_left_eq box29715_14_gram10_right_eq box29715_14_gram11_checked box29715_14_gram24_checked

def box29715_14_gram2 : Tree 12 := .split 0 0x0 2 4 (-134966372540321) box29715_14_gram3 box29715_14_gram10
private theorem box29715_14_gram2_checked : box29715_14_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram2_run box29715_14_gram2_left_eq box29715_14_gram2_right_eq box29715_14_gram3_checked box29715_14_gram10_checked

private def box29715_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram1_right.bind (run row29715Orientation.signs 16 0x4382837243727352321073a57584874285324251534152418321432121303210))).map Grid.toRows)
private def box29715_14_gram29_run0 : Option (Grid 12) := box29715_14_gram29_run0Rows.map Grid.ofRows
private theorem box29715_14_gram29_run0_eq : (box29715_14_gram1_right.bind (run row29715Orientation.signs 16 0x4382837243727352321073a57584874285324251534152418321432121303210)) = box29715_14_gram29_run0 := by decide +kernel

private theorem box29715_14_gram29_run : box29715_14_gram1_right.bind (run row29715Orientation.signs 16 0x4382837243727352321073a57584874285324251534152418321432121303210) = box29715_14_gram29_run0 :=
  box29715_14_gram29_run0_eq

def box29715_14_gram29 : Tree 12 := .close 16 0x4382837243727352321073a57584874285324251534152418321432121303210
private theorem box29715_14_gram29_checked : box29715_14_gram29.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram29_run (by decide +kernel)

def box29715_14_gram1 : Tree 12 := .split 1 0x2140 1 2 (83817882427337) box29715_14_gram2 box29715_14_gram29
theorem box29715_14_gram1_checked : box29715_14_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram1_run box29715_14_gram1_left_eq box29715_14_gram1_right_eq box29715_14_gram2_checked box29715_14_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
