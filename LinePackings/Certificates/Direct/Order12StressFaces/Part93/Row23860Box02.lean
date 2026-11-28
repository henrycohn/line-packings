module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23860_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (204157319045446, 204342036998912)))).map Grid.toRows)
private def box23860_2_start : Option (Grid 12) := box23860_2_startRows.map Grid.ofRows
private theorem box23860_2_start_eq : (some (angleStart row23860Pattern row23860Cuts (204157319045446, 204342036998912))) = box23860_2_start := by decide +kernel

private def box23860_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_start.bind (run row23860Orientation.signs 10 0x2153213032102153213032102153213032102153))).map Grid.toRows)
private def box23860_2_gram0_run0 : Option (Grid 12) := box23860_2_gram0_run0Rows.map Grid.ofRows
private theorem box23860_2_gram0_run0_eq : (box23860_2_start.bind (run row23860Orientation.signs 10 0x2153213032102153213032102153213032102153)) = box23860_2_gram0_run0 := by decide +kernel

private theorem box23860_2_gram0_run : box23860_2_start.bind (run row23860Orientation.signs 10 0x2153213032102153213032102153213032102153) = box23860_2_gram0_run0 :=
  box23860_2_gram0_run0_eq

private def box23860_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram0_run0 0 0 1 11 (109511385614276) false).map Grid.toRows)
private def box23860_2_gram0_left : Option (Grid 12) := box23860_2_gram0_leftRows.map Grid.ofRows
private theorem box23860_2_gram0_left_eq : splitChild? row23860Orientation.signs box23860_2_gram0_run0 0 0 1 11 (109511385614276) false = box23860_2_gram0_left := by decide +kernel

private def box23860_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram0_run0 0 0 1 11 (109511385614276) true).map Grid.toRows)
private def box23860_2_gram0_right : Option (Grid 12) := box23860_2_gram0_rightRows.map Grid.ofRows
private theorem box23860_2_gram0_right_eq : splitChild? row23860Orientation.signs box23860_2_gram0_run0 0 0 1 11 (109511385614276) true = box23860_2_gram0_right := by decide +kernel

private def box23860_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram0_left.bind (run row23860Orientation.signs 25 0x7385753273857532738575327385753273857532502121303210738521537532213032107385215321303210215321303210))).map Grid.toRows)
private def box23860_2_gram1_run0 : Option (Grid 12) := box23860_2_gram1_run0Rows.map Grid.ofRows
private theorem box23860_2_gram1_run0_eq : (box23860_2_gram0_left.bind (run row23860Orientation.signs 25 0x7385753273857532738575327385753273857532502121303210738521537532213032107385215321303210215321303210)) = box23860_2_gram1_run0 := by decide +kernel

private theorem box23860_2_gram1_run : box23860_2_gram0_left.bind (run row23860Orientation.signs 25 0x7385753273857532738575327385753273857532502121303210738521537532213032107385215321303210215321303210) = box23860_2_gram1_run0 :=
  box23860_2_gram1_run0_eq

private def box23860_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram1_run0 0 0 1 11 (62096059921958) false).map Grid.toRows)
private def box23860_2_gram1_left : Option (Grid 12) := box23860_2_gram1_leftRows.map Grid.ofRows
private theorem box23860_2_gram1_left_eq : splitChild? row23860Orientation.signs box23860_2_gram1_run0 0 0 1 11 (62096059921958) false = box23860_2_gram1_left := by decide +kernel

private def box23860_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram1_run0 0 0 1 11 (62096059921958) true).map Grid.toRows)
private def box23860_2_gram1_right : Option (Grid 12) := box23860_2_gram1_rightRows.map Grid.ofRows
private theorem box23860_2_gram1_right_eq : splitChild? row23860Orientation.signs box23860_2_gram1_run0 0 0 1 11 (62096059921958) true = box23860_2_gram1_right := by decide +kernel

private def box23860_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram1_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753274329581432194603240213074a994a7738597a49863975342532153954391436342604295327532743286b154b1923143219460324021307385b154619342532153914363426042753254b14051432150219460324021307385b154425354b140514321502132402130b15442532153753254b143213240b154425354b1432142b5b15454b1b251))).map Grid.toRows)
private def box23860_2_gram2_run0 : Option (Grid 12) := box23860_2_gram2_run0Rows.map Grid.ofRows
private theorem box23860_2_gram2_run0_eq : (box23860_2_gram1_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753274329581432194603240213074a994a7738597a49863975342532153954391436342604295327532743286b154b1923143219460324021307385b154619342532153914363426042753254b14051432150219460324021307385b154425354b140514321502132402130b15442532153753254b143213240b154425354b1432142b5b15454b1b251)) = box23860_2_gram2_run0 := by decide +kernel

private def box23860_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram2_run0.bind (run row23860Orientation.signs 32 0x74a994a797a49753753274329581432194603240213074a994a7738597a49863975342532153954391436342604295327532743286b154b1923143219460324021307385b154619342532153914363426042))).map Grid.toRows)
private def box23860_2_gram2_run32 : Option (Grid 12) := box23860_2_gram2_run32Rows.map Grid.ofRows
private theorem box23860_2_gram2_run32_eq : (box23860_2_gram2_run0.bind (run row23860Orientation.signs 32 0x74a994a797a49753753274329581432194603240213074a994a7738597a49863975342532153954391436342604295327532743286b154b1923143219460324021307385b154619342532153914363426042)) = box23860_2_gram2_run32 := by decide +kernel

private def box23860_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram2_run32.bind (run row23860Orientation.signs 9 0x74a994a797a4975375327432958143219460))).map Grid.toRows)
private def box23860_2_gram2_run64 : Option (Grid 12) := box23860_2_gram2_run64Rows.map Grid.ofRows
private theorem box23860_2_gram2_run64_eq : (box23860_2_gram2_run32.bind (run row23860Orientation.signs 9 0x74a994a797a4975375327432958143219460)) = box23860_2_gram2_run64 := by decide +kernel

private theorem box23860_2_gram2_run : box23860_2_gram1_left.bind (run row23860Orientation.signs 73 0x74a994a797a49753753274329581432194603240213074a994a7738597a49863975342532153954391436342604295327532743286b154b1923143219460324021307385b154619342532153914363426042753254b14051432150219460324021307385b154425354b140514321502132402130b15442532153753254b143213240b154425354b1432142b5b15454b1b251) = box23860_2_gram2_run64 :=
  run_from_eq row23860Orientation.signs 32 41 0x74a994a797a49753753274329581432194603240213074a994a7738597a49863975342532153954391436342604295327532743286b154b1923143219460324021307385b154619342532153914363426042753254b14051432150219460324021307385b154425354b140514321502132402130b15442532153753254b143213240b154425354b1432142b5b15454b1b251 box23860_2_gram2_run0_eq (run_from_eq row23860Orientation.signs 32 9 0x74a994a797a49753753274329581432194603240213074a994a7738597a49863975342532153954391436342604295327532743286b154b1923143219460324021307385b154619342532153914363426042 box23860_2_gram2_run32_eq (box23860_2_gram2_run64_eq))

def box23860_2_gram2 : Tree 12 := .close 73 0x74a994a797a49753753274329581432194603240213074a994a7738597a49863975342532153954391436342604295327532743286b154b1923143219460324021307385b154619342532153914363426042753254b14051432150219460324021307385b154425354b140514321502132402130b15442532153753254b143213240b154425354b1432142b5b15454b1b251
private theorem box23860_2_gram2_checked : box23860_2_gram2.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box23860_2_gram2_run (by decide +kernel)

private def box23860_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
private def box23860_2_gram3_run0 : Option (Grid 12) := box23860_2_gram3_run0Rows.map Grid.ofRows
private theorem box23860_2_gram3_run0_eq : (box23860_2_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_2_gram3_run0 := by decide +kernel

private theorem box23860_2_gram3_run : box23860_2_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_2_gram3_run0 :=
  box23860_2_gram3_run0_eq

private def box23860_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram3_run0 0 0 0 5 (162932226741977) false).map Grid.toRows)
private def box23860_2_gram3_left : Option (Grid 12) := box23860_2_gram3_leftRows.map Grid.ofRows
private theorem box23860_2_gram3_left_eq : splitChild? row23860Orientation.signs box23860_2_gram3_run0 0 0 0 5 (162932226741977) false = box23860_2_gram3_left := by decide +kernel

private def box23860_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram3_run0 0 0 0 5 (162932226741977) true).map Grid.toRows)
private def box23860_2_gram3_right : Option (Grid 12) := box23860_2_gram3_rightRows.map Grid.ofRows
private theorem box23860_2_gram3_right_eq : splitChild? row23860Orientation.signs box23860_2_gram3_run0 0 0 0 5 (162932226741977) true = box23860_2_gram3_right := by decide +kernel

private def box23860_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram3_left.bind (run row23860Orientation.signs 32 0x207442734372734270427432703243214260215021304210321074a994a7738597a49753745370539562605295327532405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310))).map Grid.toRows)
private def box23860_2_gram4_run0 : Option (Grid 12) := box23860_2_gram4_run0Rows.map Grid.ofRows
private theorem box23860_2_gram4_run0_eq : (box23860_2_gram3_left.bind (run row23860Orientation.signs 32 0x207442734372734270427432703243214260215021304210321074a994a7738597a49753745370539562605295327532405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310)) = box23860_2_gram4_run0 := by decide +kernel

private def box23860_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram4_run0.bind (run row23860Orientation.signs 16 0x207442734372734270427432703243214260215021304210321074a994a77385))).map Grid.toRows)
private def box23860_2_gram4_run32 : Option (Grid 12) := box23860_2_gram4_run32Rows.map Grid.ofRows
private theorem box23860_2_gram4_run32_eq : (box23860_2_gram4_run0.bind (run row23860Orientation.signs 16 0x207442734372734270427432703243214260215021304210321074a994a77385)) = box23860_2_gram4_run32 := by decide +kernel

private theorem box23860_2_gram4_run : box23860_2_gram3_left.bind (run row23860Orientation.signs 48 0x207442734372734270427432703243214260215021304210321074a994a7738597a49753745370539562605295327532405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310) = box23860_2_gram4_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x207442734372734270427432703243214260215021304210321074a994a7738597a49753745370539562605295327532405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310 box23860_2_gram4_run0_eq (box23860_2_gram4_run32_eq)

def box23860_2_gram4 : Tree 12 := .close 48 0x207442734372734270427432703243214260215021304210321074a994a7738597a49753745370539562605295327532405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310
private theorem box23860_2_gram4_checked : box23860_2_gram4.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box23860_2_gram4_run (by decide +kernel)

private def box23860_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram3_right.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
private def box23860_2_gram5_run0 : Option (Grid 12) := box23860_2_gram5_run0Rows.map Grid.ofRows
private theorem box23860_2_gram5_run0_eq : (box23860_2_gram3_right.bind (run row23860Orientation.signs 1 0x4251)) = box23860_2_gram5_run0 := by decide +kernel

private theorem box23860_2_gram5_run : box23860_2_gram3_right.bind (run row23860Orientation.signs 1 0x4251) = box23860_2_gram5_run0 :=
  box23860_2_gram5_run0_eq

private def box23860_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram5_run0 0 0 1 11 (85803722768117) false).map Grid.toRows)
private def box23860_2_gram5_left : Option (Grid 12) := box23860_2_gram5_leftRows.map Grid.ofRows
private theorem box23860_2_gram5_left_eq : splitChild? row23860Orientation.signs box23860_2_gram5_run0 0 0 1 11 (85803722768117) false = box23860_2_gram5_left := by decide +kernel

private def box23860_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram5_run0 0 0 1 11 (85803722768117) true).map Grid.toRows)
private def box23860_2_gram5_right : Option (Grid 12) := box23860_2_gram5_rightRows.map Grid.ofRows
private theorem box23860_2_gram5_right_eq : splitChild? row23860Orientation.signs box23860_2_gram5_run0 0 0 1 11 (85803722768117) true = box23860_2_gram5_right := by decide +kernel

private def box23860_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram5_left.bind (run row23860Orientation.signs 3 0x4321425354b1))).map Grid.toRows)
private def box23860_2_gram6_run0 : Option (Grid 12) := box23860_2_gram6_run0Rows.map Grid.ofRows
private theorem box23860_2_gram6_run0_eq : (box23860_2_gram5_left.bind (run row23860Orientation.signs 3 0x4321425354b1)) = box23860_2_gram6_run0 := by decide +kernel

private theorem box23860_2_gram6_run : box23860_2_gram5_left.bind (run row23860Orientation.signs 3 0x4321425354b1) = box23860_2_gram6_run0 :=
  box23860_2_gram6_run0_eq

private def box23860_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram6_run0 0 0 0 5 (183637131870444) false).map Grid.toRows)
private def box23860_2_gram6_left : Option (Grid 12) := box23860_2_gram6_leftRows.map Grid.ofRows
private theorem box23860_2_gram6_left_eq : splitChild? row23860Orientation.signs box23860_2_gram6_run0 0 0 0 5 (183637131870444) false = box23860_2_gram6_left := by decide +kernel

private def box23860_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram6_run0 0 0 0 5 (183637131870444) true).map Grid.toRows)
private def box23860_2_gram6_right : Option (Grid 12) := box23860_2_gram6_rightRows.map Grid.ofRows
private theorem box23860_2_gram6_right_eq : splitChild? row23860Orientation.signs box23860_2_gram6_run0 0 0 0 5 (183637131870444) true = box23860_2_gram6_right := by decide +kernel

private def box23860_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram6_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537453956275329231946065402130321074a994a7738597a49753745321539562605275329231321074a994a7738597a497537453215395627532923191b0b960946065402130321073852153605275326540213032107385605275324351b05140512150654095305310))).map Grid.toRows)
private def box23860_2_gram7_run0 : Option (Grid 12) := box23860_2_gram7_run0Rows.map Grid.ofRows
private theorem box23860_2_gram7_run0_eq : (box23860_2_gram6_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537453956275329231946065402130321074a994a7738597a49753745321539562605275329231321074a994a7738597a497537453215395627532923191b0b960946065402130321073852153605275326540213032107385605275324351b05140512150654095305310)) = box23860_2_gram7_run0 := by decide +kernel

private def box23860_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram7_run0.bind (run row23860Orientation.signs 25 0x74a994a797a497537453956275329231946065402130321074a994a7738597a49753745321539562605275329231321074a9))).map Grid.toRows)
private def box23860_2_gram7_run32 : Option (Grid 12) := box23860_2_gram7_run32Rows.map Grid.ofRows
private theorem box23860_2_gram7_run32_eq : (box23860_2_gram7_run0.bind (run row23860Orientation.signs 25 0x74a994a797a497537453956275329231946065402130321074a994a7738597a49753745321539562605275329231321074a9)) = box23860_2_gram7_run32 := by decide +kernel

private theorem box23860_2_gram7_run : box23860_2_gram6_left.bind (run row23860Orientation.signs 57 0x74a994a797a497537453956275329231946065402130321074a994a7738597a49753745321539562605275329231321074a994a7738597a497537453215395627532923191b0b960946065402130321073852153605275326540213032107385605275324351b05140512150654095305310) = box23860_2_gram7_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x74a994a797a497537453956275329231946065402130321074a994a7738597a49753745321539562605275329231321074a994a7738597a497537453215395627532923191b0b960946065402130321073852153605275326540213032107385605275324351b05140512150654095305310 box23860_2_gram7_run0_eq (box23860_2_gram7_run32_eq)

def box23860_2_gram7 : Tree 12 := .close 57 0x74a994a797a497537453956275329231946065402130321074a994a7738597a49753745321539562605275329231321074a994a7738597a497537453215395627532923191b0b960946065402130321073852153605275326540213032107385605275324351b05140512150654095305310
private theorem box23860_2_gram7_checked : box23860_2_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box23860_2_gram7_run (by decide +kernel)

private def box23860_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram6_right.bind (run row23860Orientation.signs 26 0x73857532738575327385753232107385215375323210738521537532953191b0b9609460321021534351b0514051215095305310))).map Grid.toRows)
private def box23860_2_gram8_run0 : Option (Grid 12) := box23860_2_gram8_run0Rows.map Grid.ofRows
private theorem box23860_2_gram8_run0_eq : (box23860_2_gram6_right.bind (run row23860Orientation.signs 26 0x73857532738575327385753232107385215375323210738521537532953191b0b9609460321021534351b0514051215095305310)) = box23860_2_gram8_run0 := by decide +kernel

private theorem box23860_2_gram8_run : box23860_2_gram6_right.bind (run row23860Orientation.signs 26 0x73857532738575327385753232107385215375323210738521537532953191b0b9609460321021534351b0514051215095305310) = box23860_2_gram8_run0 :=
  box23860_2_gram8_run0_eq

private def box23860_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram8_run0 0 0 1 11 (73949891345037) false).map Grid.toRows)
private def box23860_2_gram8_left : Option (Grid 12) := box23860_2_gram8_leftRows.map Grid.ofRows
private theorem box23860_2_gram8_left_eq : splitChild? row23860Orientation.signs box23860_2_gram8_run0 0 0 1 11 (73949891345037) false = box23860_2_gram8_left := by decide +kernel

private def box23860_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram8_run0 0 0 1 11 (73949891345037) true).map Grid.toRows)
private def box23860_2_gram8_right : Option (Grid 12) := box23860_2_gram8_rightRows.map Grid.ofRows
private theorem box23860_2_gram8_right_eq : splitChild? row23860Orientation.signs box23860_2_gram8_run0 0 0 1 11 (73949891345037) true = box23860_2_gram8_right := by decide +kernel

private def box23860_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram8_left.bind (run row23860Orientation.signs 20 0x74a994a797a49753743295b1435194b091b0b96074a994a797a497537453425395b154b1b05191b0))).map Grid.toRows)
private def box23860_2_gram9_run0 : Option (Grid 12) := box23860_2_gram9_run0Rows.map Grid.ofRows
private theorem box23860_2_gram9_run0_eq : (box23860_2_gram8_left.bind (run row23860Orientation.signs 20 0x74a994a797a49753743295b1435194b091b0b96074a994a797a497537453425395b154b1b05191b0)) = box23860_2_gram9_run0 := by decide +kernel

private theorem box23860_2_gram9_run : box23860_2_gram8_left.bind (run row23860Orientation.signs 20 0x74a994a797a49753743295b1435194b091b0b96074a994a797a497537453425395b154b1b05191b0) = box23860_2_gram9_run0 :=
  box23860_2_gram9_run0_eq

def box23860_2_gram9 : Tree 12 := .close 20 0x74a994a797a49753743295b1435194b091b0b96074a994a797a497537453425395b154b1b05191b0
private theorem box23860_2_gram9_checked : box23860_2_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box23860_2_gram9_run (by decide +kernel)

private def box23860_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram8_right.bind (run row23860Orientation.signs 32 0x327432544273425343727342324074a994a7738597a4975374534253753243514051954194b091b0b960324094a7738597a49753745342539543753254b1b051))).map Grid.toRows)
private def box23860_2_gram10_run0 : Option (Grid 12) := box23860_2_gram10_run0Rows.map Grid.ofRows
private theorem box23860_2_gram10_run0_eq : (box23860_2_gram8_right.bind (run row23860Orientation.signs 32 0x327432544273425343727342324074a994a7738597a4975374534253753243514051954194b091b0b960324094a7738597a49753745342539543753254b1b051)) = box23860_2_gram10_run0 := by decide +kernel

private theorem box23860_2_gram10_run : box23860_2_gram8_right.bind (run row23860Orientation.signs 32 0x327432544273425343727342324074a994a7738597a4975374534253753243514051954194b091b0b960324094a7738597a49753745342539543753254b1b051) = box23860_2_gram10_run0 :=
  box23860_2_gram10_run0_eq

def box23860_2_gram10 : Tree 12 := .close 32 0x327432544273425343727342324074a994a7738597a4975374534253753243514051954194b091b0b960324094a7738597a49753745342539543753254b1b051
private theorem box23860_2_gram10_checked : box23860_2_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box23860_2_gram10_run (by decide +kernel)

def box23860_2_gram8 : Tree 12 := .split 26 0x73857532738575327385753232107385215375323210738521537532953191b0b9609460321021534351b0514051215095305310 1 11 (73949891345037) box23860_2_gram9 box23860_2_gram10
private theorem box23860_2_gram8_checked : box23860_2_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_2_gram8_run box23860_2_gram8_left_eq box23860_2_gram8_right_eq box23860_2_gram9_checked box23860_2_gram10_checked

def box23860_2_gram6 : Tree 12 := .split 3 0x4321425354b1 0 5 (183637131870444) box23860_2_gram7 box23860_2_gram8
private theorem box23860_2_gram6_checked : box23860_2_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_2_gram6_run box23860_2_gram6_left_eq box23860_2_gram6_right_eq box23860_2_gram7_checked box23860_2_gram8_checked

private def box23860_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram5_right.bind (run row23860Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23860_2_gram11_run0 : Option (Grid 12) := box23860_2_gram11_run0Rows.map Grid.ofRows
private theorem box23860_2_gram11_run0_eq : (box23860_2_gram5_right.bind (run row23860Orientation.signs 2 0x405154b1)) = box23860_2_gram11_run0 := by decide +kernel

private theorem box23860_2_gram11_run : box23860_2_gram5_right.bind (run row23860Orientation.signs 2 0x405154b1) = box23860_2_gram11_run0 :=
  box23860_2_gram11_run0_eq

private def box23860_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram11_run0 0 0 0 5 (183637131870444) false).map Grid.toRows)
private def box23860_2_gram11_left : Option (Grid 12) := box23860_2_gram11_leftRows.map Grid.ofRows
private theorem box23860_2_gram11_left_eq : splitChild? row23860Orientation.signs box23860_2_gram11_run0 0 0 0 5 (183637131870444) false = box23860_2_gram11_left := by decide +kernel

private def box23860_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram11_run0 0 0 0 5 (183637131870444) true).map Grid.toRows)
private def box23860_2_gram11_right : Option (Grid 12) := box23860_2_gram11_rightRows.map Grid.ofRows
private theorem box23860_2_gram11_right_eq : splitChild? row23860Orientation.signs box23860_2_gram11_run0 0 0 0 5 (183637131870444) true = box23860_2_gram11_right := by decide +kernel

private def box23860_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram11_left.bind (run row23860Orientation.signs 32 0x94a797a49753745395627532923195402130321074a994a7738597a4975374532153956275329231946091602130321073852153753264b061402130321061b573852153605275324351b0514051654095305310))).map Grid.toRows)
private def box23860_2_gram12_run0 : Option (Grid 12) := box23860_2_gram12_run0Rows.map Grid.ofRows
private theorem box23860_2_gram12_run0_eq : (box23860_2_gram11_left.bind (run row23860Orientation.signs 32 0x94a797a49753745395627532923195402130321074a994a7738597a4975374532153956275329231946091602130321073852153753264b061402130321061b573852153605275324351b0514051654095305310)) = box23860_2_gram12_run0 := by decide +kernel

private def box23860_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram12_run0.bind (run row23860Orientation.signs 10 0x94a797a497537453956275329231954021303210))).map Grid.toRows)
private def box23860_2_gram12_run32 : Option (Grid 12) := box23860_2_gram12_run32Rows.map Grid.ofRows
private theorem box23860_2_gram12_run32_eq : (box23860_2_gram12_run0.bind (run row23860Orientation.signs 10 0x94a797a497537453956275329231954021303210)) = box23860_2_gram12_run32 := by decide +kernel

private theorem box23860_2_gram12_run : box23860_2_gram11_left.bind (run row23860Orientation.signs 42 0x94a797a49753745395627532923195402130321074a994a7738597a4975374532153956275329231946091602130321073852153753264b061402130321061b573852153605275324351b0514051654095305310) = box23860_2_gram12_run32 :=
  run_from_eq row23860Orientation.signs 32 10 0x94a797a49753745395627532923195402130321074a994a7738597a4975374532153956275329231946091602130321073852153753264b061402130321061b573852153605275324351b0514051654095305310 box23860_2_gram12_run0_eq (box23860_2_gram12_run32_eq)

def box23860_2_gram12 : Tree 12 := .close 42 0x94a797a49753745395627532923195402130321074a994a7738597a4975374532153956275329231946091602130321073852153753264b061402130321061b573852153605275324351b0514051654095305310
private theorem box23860_2_gram12_checked : box23860_2_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box23860_2_gram12_run (by decide +kernel)

private def box23860_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram11_right.bind (run row23860Orientation.signs 11 0x32107385215375327385753232102153215095305310))).map Grid.toRows)
private def box23860_2_gram13_run0 : Option (Grid 12) := box23860_2_gram13_run0Rows.map Grid.ofRows
private theorem box23860_2_gram13_run0_eq : (box23860_2_gram11_right.bind (run row23860Orientation.signs 11 0x32107385215375327385753232102153215095305310)) = box23860_2_gram13_run0 := by decide +kernel

private theorem box23860_2_gram13_run : box23860_2_gram11_right.bind (run row23860Orientation.signs 11 0x32107385215375327385753232102153215095305310) = box23860_2_gram13_run0 :=
  box23860_2_gram13_run0_eq

private def box23860_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram13_run0 0 0 1 11 (97657554191196) false).map Grid.toRows)
private def box23860_2_gram13_left : Option (Grid 12) := box23860_2_gram13_leftRows.map Grid.ofRows
private theorem box23860_2_gram13_left_eq : splitChild? row23860Orientation.signs box23860_2_gram13_run0 0 0 1 11 (97657554191196) false = box23860_2_gram13_left := by decide +kernel

private def box23860_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram13_run0 0 0 1 11 (97657554191196) true).map Grid.toRows)
private def box23860_2_gram13_right : Option (Grid 12) := box23860_2_gram13_rightRows.map Grid.ofRows
private theorem box23860_2_gram13_right_eq : splitChild? row23860Orientation.signs box23860_2_gram13_run0 0 0 1 11 (97657554191196) true = box23860_2_gram13_right := by decide +kernel

private def box23860_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram13_left.bind (run row23860Orientation.signs 17 0x4372324074a994a797a4975374534253753243519541953194b091b0b96054b1b051))).map Grid.toRows)
private def box23860_2_gram14_run0 : Option (Grid 12) := box23860_2_gram14_run0Rows.map Grid.ofRows
private theorem box23860_2_gram14_run0_eq : (box23860_2_gram13_left.bind (run row23860Orientation.signs 17 0x4372324074a994a797a4975374534253753243519541953194b091b0b96054b1b051)) = box23860_2_gram14_run0 := by decide +kernel

private theorem box23860_2_gram14_run : box23860_2_gram13_left.bind (run row23860Orientation.signs 17 0x4372324074a994a797a4975374534253753243519541953194b091b0b96054b1b051) = box23860_2_gram14_run0 :=
  box23860_2_gram14_run0_eq

def box23860_2_gram14 : Tree 12 := .close 17 0x4372324074a994a797a4975374534253753243519541953194b091b0b96054b1b051
private theorem box23860_2_gram14_checked : box23860_2_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_2_gram14_run (by decide +kernel)

private def box23860_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram13_right.bind (run row23860Orientation.signs 26 0x3274325442737453425343727342324074a994a7738597a4975374534253753243514051954194b091b0b9607385753254b1b051))).map Grid.toRows)
private def box23860_2_gram15_run0 : Option (Grid 12) := box23860_2_gram15_run0Rows.map Grid.ofRows
private theorem box23860_2_gram15_run0_eq : (box23860_2_gram13_right.bind (run row23860Orientation.signs 26 0x3274325442737453425343727342324074a994a7738597a4975374534253753243514051954194b091b0b9607385753254b1b051)) = box23860_2_gram15_run0 := by decide +kernel

private theorem box23860_2_gram15_run : box23860_2_gram13_right.bind (run row23860Orientation.signs 26 0x3274325442737453425343727342324074a994a7738597a4975374534253753243514051954194b091b0b9607385753254b1b051) = box23860_2_gram15_run0 :=
  box23860_2_gram15_run0_eq

def box23860_2_gram15 : Tree 12 := .close 26 0x3274325442737453425343727342324074a994a7738597a4975374534253753243514051954194b091b0b9607385753254b1b051
private theorem box23860_2_gram15_checked : box23860_2_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_2_gram15_run (by decide +kernel)

def box23860_2_gram13 : Tree 12 := .split 11 0x32107385215375327385753232102153215095305310 1 11 (97657554191196) box23860_2_gram14 box23860_2_gram15
private theorem box23860_2_gram13_checked : box23860_2_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box23860_2_gram13_run box23860_2_gram13_left_eq box23860_2_gram13_right_eq box23860_2_gram14_checked box23860_2_gram15_checked

def box23860_2_gram11 : Tree 12 := .split 2 0x405154b1 0 5 (183637131870444) box23860_2_gram12 box23860_2_gram13
private theorem box23860_2_gram11_checked : box23860_2_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_2_gram11_run box23860_2_gram11_left_eq box23860_2_gram11_right_eq box23860_2_gram12_checked box23860_2_gram13_checked

def box23860_2_gram5 : Tree 12 := .split 1 0x4251 1 11 (85803722768117) box23860_2_gram6 box23860_2_gram11
private theorem box23860_2_gram5_checked : box23860_2_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_2_gram5_run box23860_2_gram5_left_eq box23860_2_gram5_right_eq box23860_2_gram6_checked box23860_2_gram11_checked

def box23860_2_gram3 : Tree 12 := .split 3 0x4381845154b1 0 5 (162932226741977) box23860_2_gram4 box23860_2_gram5
private theorem box23860_2_gram3_checked : box23860_2_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_2_gram3_run box23860_2_gram3_left_eq box23860_2_gram3_right_eq box23860_2_gram4_checked box23860_2_gram5_checked

def box23860_2_gram1 : Tree 12 := .split 25 0x7385753273857532738575327385753273857532502121303210738521537532213032107385215321303210215321303210 1 11 (62096059921958) box23860_2_gram2 box23860_2_gram3
private theorem box23860_2_gram1_checked : box23860_2_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_2_gram1_run box23860_2_gram1_left_eq box23860_2_gram1_right_eq box23860_2_gram2_checked box23860_2_gram3_checked

private def box23860_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram0_right.bind (run row23860Orientation.signs 8 0x50212130321073857532213032107385))).map Grid.toRows)
private def box23860_2_gram16_run0 : Option (Grid 12) := box23860_2_gram16_run0Rows.map Grid.ofRows
private theorem box23860_2_gram16_run0_eq : (box23860_2_gram0_right.bind (run row23860Orientation.signs 8 0x50212130321073857532213032107385)) = box23860_2_gram16_run0 := by decide +kernel

private theorem box23860_2_gram16_run : box23860_2_gram0_right.bind (run row23860Orientation.signs 8 0x50212130321073857532213032107385) = box23860_2_gram16_run0 :=
  box23860_2_gram16_run0_eq

private def box23860_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram16_run0 0 0 1 11 (156926711306594) false).map Grid.toRows)
private def box23860_2_gram16_left : Option (Grid 12) := box23860_2_gram16_leftRows.map Grid.ofRows
private theorem box23860_2_gram16_left_eq : splitChild? row23860Orientation.signs box23860_2_gram16_run0 0 0 1 11 (156926711306594) false = box23860_2_gram16_left := by decide +kernel

private def box23860_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram16_run0 0 0 1 11 (156926711306594) true).map Grid.toRows)
private def box23860_2_gram16_right : Option (Grid 12) := box23860_2_gram16_rightRows.map Grid.ofRows
private theorem box23860_2_gram16_right_eq : splitChild? row23860Orientation.signs box23860_2_gram16_run0 0 0 1 11 (156926711306594) true = box23860_2_gram16_right := by decide +kernel

private def box23860_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram16_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051))).map Grid.toRows)
private def box23860_2_gram17_run0 : Option (Grid 12) := box23860_2_gram17_run0Rows.map Grid.ofRows
private theorem box23860_2_gram17_run0_eq : (box23860_2_gram16_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051)) = box23860_2_gram17_run0 := by decide +kernel

private theorem box23860_2_gram17_run : box23860_2_gram16_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051) = box23860_2_gram17_run0 :=
  box23860_2_gram17_run0_eq

private def box23860_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram17_run0 0 0 0 5 (162932226741977) false).map Grid.toRows)
private def box23860_2_gram17_left : Option (Grid 12) := box23860_2_gram17_leftRows.map Grid.ofRows
private theorem box23860_2_gram17_left_eq : splitChild? row23860Orientation.signs box23860_2_gram17_run0 0 0 0 5 (162932226741977) false = box23860_2_gram17_left := by decide +kernel

private def box23860_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram17_run0 0 0 0 5 (162932226741977) true).map Grid.toRows)
private def box23860_2_gram17_right : Option (Grid 12) := box23860_2_gram17_rightRows.map Grid.ofRows
private theorem box23860_2_gram17_right_eq : splitChild? row23860Orientation.signs box23860_2_gram17_run0 0 0 0 5 (162932226741977) true = box23860_2_gram17_right := by decide +kernel

private def box23860_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram17_left.bind (run row23860Orientation.signs 26 0x94a797a4975374537532435143219560946054604260215065402130531043103210738560527532405150215460215065405310))).map Grid.toRows)
private def box23860_2_gram18_run0 : Option (Grid 12) := box23860_2_gram18_run0Rows.map Grid.ofRows
private theorem box23860_2_gram18_run0_eq : (box23860_2_gram17_left.bind (run row23860Orientation.signs 26 0x94a797a4975374537532435143219560946054604260215065402130531043103210738560527532405150215460215065405310)) = box23860_2_gram18_run0 := by decide +kernel

private theorem box23860_2_gram18_run : box23860_2_gram17_left.bind (run row23860Orientation.signs 26 0x94a797a4975374537532435143219560946054604260215065402130531043103210738560527532405150215460215065405310) = box23860_2_gram18_run0 :=
  box23860_2_gram18_run0_eq

def box23860_2_gram18 : Tree 12 := .close 26 0x94a797a4975374537532435143219560946054604260215065402130531043103210738560527532405150215460215065405310
private theorem box23860_2_gram18_checked : box23860_2_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_2_gram18_run (by decide +kernel)

private def box23860_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram17_right.bind (run row23860Orientation.signs 24 0x2153321073852153753221303210738521537532213032107385215375322130321073852153753261b5654095305310))).map Grid.toRows)
private def box23860_2_gram19_run0 : Option (Grid 12) := box23860_2_gram19_run0Rows.map Grid.ofRows
private theorem box23860_2_gram19_run0_eq : (box23860_2_gram17_right.bind (run row23860Orientation.signs 24 0x2153321073852153753221303210738521537532213032107385215375322130321073852153753261b5654095305310)) = box23860_2_gram19_run0 := by decide +kernel

private theorem box23860_2_gram19_run : box23860_2_gram17_right.bind (run row23860Orientation.signs 24 0x2153321073852153753221303210738521537532213032107385215375322130321073852153753261b5654095305310) = box23860_2_gram19_run0 :=
  box23860_2_gram19_run0_eq

private def box23860_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram19_run0 0 0 1 11 (133219048460435) false).map Grid.toRows)
private def box23860_2_gram19_left : Option (Grid 12) := box23860_2_gram19_leftRows.map Grid.ofRows
private theorem box23860_2_gram19_left_eq : splitChild? row23860Orientation.signs box23860_2_gram19_run0 0 0 1 11 (133219048460435) false = box23860_2_gram19_left := by decide +kernel

private def box23860_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram19_run0 0 0 1 11 (133219048460435) true).map Grid.toRows)
private def box23860_2_gram19_right : Option (Grid 12) := box23860_2_gram19_rightRows.map Grid.ofRows
private theorem box23860_2_gram19_right_eq : splitChild? row23860Orientation.signs box23860_2_gram19_run0 0 0 1 11 (133219048460435) true = box23860_2_gram19_right := by decide +kernel

private def box23860_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram19_left.bind (run row23860Orientation.signs 7 0x94b061b54251405143b054b1b051))).map Grid.toRows)
private def box23860_2_gram20_run0 : Option (Grid 12) := box23860_2_gram20_run0Rows.map Grid.ofRows
private theorem box23860_2_gram20_run0_eq : (box23860_2_gram19_left.bind (run row23860Orientation.signs 7 0x94b061b54251405143b054b1b051)) = box23860_2_gram20_run0 := by decide +kernel

private theorem box23860_2_gram20_run : box23860_2_gram19_left.bind (run row23860Orientation.signs 7 0x94b061b54251405143b054b1b051) = box23860_2_gram20_run0 :=
  box23860_2_gram20_run0_eq

private def box23860_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram20_run0 0 0 0 5 (183637131870444) false).map Grid.toRows)
private def box23860_2_gram20_left : Option (Grid 12) := box23860_2_gram20_leftRows.map Grid.ofRows
private theorem box23860_2_gram20_left_eq : splitChild? row23860Orientation.signs box23860_2_gram20_run0 0 0 0 5 (183637131870444) false = box23860_2_gram20_left := by decide +kernel

private def box23860_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_2_gram20_run0 0 0 0 5 (183637131870444) true).map Grid.toRows)
private def box23860_2_gram20_right : Option (Grid 12) := box23860_2_gram20_rightRows.map Grid.ofRows
private theorem box23860_2_gram20_right_eq : splitChild? row23860Orientation.signs box23860_2_gram20_run0 0 0 0 5 (183637131870444) true = box23860_2_gram20_right := by decide +kernel

private def box23860_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram20_left.bind (run row23860Orientation.signs 32 0x976276427640742074a994a797a49753745370539562605275327032432194b064b092b0b96094604260425095406540213032107385b253215360527532b261b3514351b251b0514051215065405310))).map Grid.toRows)
private def box23860_2_gram21_run0 : Option (Grid 12) := box23860_2_gram21_run0Rows.map Grid.ofRows
private theorem box23860_2_gram21_run0_eq : (box23860_2_gram20_left.bind (run row23860Orientation.signs 32 0x976276427640742074a994a797a49753745370539562605275327032432194b064b092b0b96094604260425095406540213032107385b253215360527532b261b3514351b251b0514051215065405310)) = box23860_2_gram21_run0 := by decide +kernel

private def box23860_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram21_run0.bind (run row23860Orientation.signs 8 0x976276427640742074a994a797a49753))).map Grid.toRows)
private def box23860_2_gram21_run32 : Option (Grid 12) := box23860_2_gram21_run32Rows.map Grid.ofRows
private theorem box23860_2_gram21_run32_eq : (box23860_2_gram21_run0.bind (run row23860Orientation.signs 8 0x976276427640742074a994a797a49753)) = box23860_2_gram21_run32 := by decide +kernel

private theorem box23860_2_gram21_run : box23860_2_gram20_left.bind (run row23860Orientation.signs 40 0x976276427640742074a994a797a49753745370539562605275327032432194b064b092b0b96094604260425095406540213032107385b253215360527532b261b3514351b251b0514051215065405310) = box23860_2_gram21_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x976276427640742074a994a797a49753745370539562605275327032432194b064b092b0b96094604260425095406540213032107385b253215360527532b261b3514351b251b0514051215065405310 box23860_2_gram21_run0_eq (box23860_2_gram21_run32_eq)

def box23860_2_gram21 : Tree 12 := .close 40 0x976276427640742074a994a797a49753745370539562605275327032432194b064b092b0b96094604260425095406540213032107385b253215360527532b261b3514351b251b0514051215065405310
private theorem box23860_2_gram21_checked : box23860_2_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_2_gram21_run (by decide +kernel)

private def box23860_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram20_right.bind (run row23860Orientation.signs 32 0x539795b67395738597a495749753745395437532b94074a994a797a4975374539540321074a994a7738597a49753745321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310))).map Grid.toRows)
private def box23860_2_gram22_run0 : Option (Grid 12) := box23860_2_gram22_run0Rows.map Grid.ofRows
private theorem box23860_2_gram22_run0_eq : (box23860_2_gram20_right.bind (run row23860Orientation.signs 32 0x539795b67395738597a495749753745395437532b94074a994a797a4975374539540321074a994a7738597a49753745321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310)) = box23860_2_gram22_run0 := by decide +kernel

private def box23860_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram22_run0.bind (run row23860Orientation.signs 11 0x539795b67395738597a495749753745395437532b940))).map Grid.toRows)
private def box23860_2_gram22_run32 : Option (Grid 12) := box23860_2_gram22_run32Rows.map Grid.ofRows
private theorem box23860_2_gram22_run32_eq : (box23860_2_gram22_run0.bind (run row23860Orientation.signs 11 0x539795b67395738597a495749753745395437532b940)) = box23860_2_gram22_run32 := by decide +kernel

private theorem box23860_2_gram22_run : box23860_2_gram20_right.bind (run row23860Orientation.signs 43 0x539795b67395738597a495749753745395437532b94074a994a797a4975374539540321074a994a7738597a49753745321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310) = box23860_2_gram22_run32 :=
  run_from_eq row23860Orientation.signs 32 11 0x539795b67395738597a495749753745395437532b94074a994a797a4975374539540321074a994a7738597a49753745321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310 box23860_2_gram22_run0_eq (box23860_2_gram22_run32_eq)

def box23860_2_gram22 : Tree 12 := .close 43 0x539795b67395738597a495749753745395437532b94074a994a797a4975374539540321074a994a7738597a49753745321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310
private theorem box23860_2_gram22_checked : box23860_2_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box23860_2_gram22_run (by decide +kernel)

def box23860_2_gram20 : Tree 12 := .split 7 0x94b061b54251405143b054b1b051 0 5 (183637131870444) box23860_2_gram21 box23860_2_gram22
private theorem box23860_2_gram20_checked : box23860_2_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box23860_2_gram20_run box23860_2_gram20_left_eq box23860_2_gram20_right_eq box23860_2_gram21_checked box23860_2_gram22_checked

private def box23860_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram19_right.bind (run row23860Orientation.signs 32 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b094609540321074a994a761b521b5738571b497a497537453b253215395627532b261b061b321432194b064b092b0b960946095406540321061b521b57385b25321537532b261b06194b064b043b042606540321061b521b57385215365b27532b26143514251405161b0b960321061b521b57385b25365b2753286b154b1b261b351b251b051))).map Grid.toRows)
private def box23860_2_gram23_run0 : Option (Grid 12) := box23860_2_gram23_run0Rows.map Grid.ofRows
private theorem box23860_2_gram23_run0_eq : (box23860_2_gram19_right.bind (run row23860Orientation.signs 32 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b094609540321074a994a761b521b5738571b497a497537453b253215395627532b261b061b321432194b064b092b0b960946095406540321061b521b57385b25321537532b261b06194b064b043b042606540321061b521b57385215365b27532b26143514251405161b0b960321061b521b57385b25365b2753286b154b1b261b351b251b051)) = box23860_2_gram23_run0 := by decide +kernel

private def box23860_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram23_run0.bind (run row23860Orientation.signs 32 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b094609540321074a994a761b521b5738571b497a497537453b253215395627532b261b061b321432194b064b092b0b960946095406540321061b521b57385b25321537532b261))).map Grid.toRows)
private def box23860_2_gram23_run32 : Option (Grid 12) := box23860_2_gram23_run32Rows.map Grid.ofRows
private theorem box23860_2_gram23_run32_eq : (box23860_2_gram23_run0.bind (run row23860Orientation.signs 32 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b094609540321074a994a761b521b5738571b497a497537453b253215395627532b261b061b321432194b064b092b0b960946095406540321061b521b57385b25321537532b261)) = box23860_2_gram23_run32 := by decide +kernel

private def box23860_2_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram23_run32.bind (run row23860Orientation.signs 32 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b0946095403210))).map Grid.toRows)
private def box23860_2_gram23_run64 : Option (Grid 12) := box23860_2_gram23_run64Rows.map Grid.ofRows
private theorem box23860_2_gram23_run64_eq : (box23860_2_gram23_run32.bind (run row23860Orientation.signs 32 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b0946095403210)) = box23860_2_gram23_run64 := by decide +kernel

private def box23860_2_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram23_run64.bind (run row23860Orientation.signs 6 0x41b661b56475b174b7647564))).map Grid.toRows)
private def box23860_2_gram23_run96 : Option (Grid 12) := box23860_2_gram23_run96Rows.map Grid.ofRows
private theorem box23860_2_gram23_run96_eq : (box23860_2_gram23_run64.bind (run row23860Orientation.signs 6 0x41b661b56475b174b7647564)) = box23860_2_gram23_run96 := by decide +kernel

private theorem box23860_2_gram23_run : box23860_2_gram19_right.bind (run row23860Orientation.signs 102 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b094609540321074a994a761b521b5738571b497a497537453b253215395627532b261b061b321432194b064b092b0b960946095406540321061b521b57385b25321537532b261b06194b064b043b042606540321061b521b57385215365b27532b26143514251405161b0b960321061b521b57385b25365b2753286b154b1b261b351b251b051) = box23860_2_gram23_run96 :=
  run_from_eq row23860Orientation.signs 32 70 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b094609540321074a994a761b521b5738571b497a497537453b253215395627532b261b061b321432194b064b092b0b960946095406540321061b521b57385b25321537532b261b06194b064b043b042606540321061b521b57385215365b27532b26143514251405161b0b960321061b521b57385b25365b2753286b154b1b261b351b251b051 box23860_2_gram23_run0_eq (run_from_eq row23860Orientation.signs 32 38 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b094609540321074a994a761b521b5738571b497a497537453b253215395627532b261b061b321432194b064b092b0b960946095406540321061b521b57385b25321537532b261 box23860_2_gram23_run32_eq (run_from_eq row23860Orientation.signs 32 6 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b0946095403210 box23860_2_gram23_run64_eq (box23860_2_gram23_run96_eq)))

def box23860_2_gram23 : Tree 12 := .close 102 0x41b661b56475b174b76475647654745365b2b732753271327621b321432164b0321074a994a721b5738571b497a497537453b25321539562b73275327681b261b321432192b094609540321074a994a761b521b5738571b497a497537453b253215395627532b261b061b321432194b064b092b0b960946095406540321061b521b57385b25321537532b261b06194b064b043b042606540321061b521b57385215365b27532b26143514251405161b0b960321061b521b57385b25365b2753286b154b1b261b351b251b051
private theorem box23860_2_gram23_checked : box23860_2_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box23860_2_gram23_run (by decide +kernel)

def box23860_2_gram19 : Tree 12 := .split 24 0x2153321073852153753221303210738521537532213032107385215375322130321073852153753261b5654095305310 1 11 (133219048460435) box23860_2_gram20 box23860_2_gram23
private theorem box23860_2_gram19_checked : box23860_2_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box23860_2_gram19_run box23860_2_gram19_left_eq box23860_2_gram19_right_eq box23860_2_gram20_checked box23860_2_gram23_checked

def box23860_2_gram17 : Tree 12 := .split 8 0x95b6b960b06161b561b0654054b1b051 0 5 (162932226741977) box23860_2_gram18 box23860_2_gram19
private theorem box23860_2_gram17_checked : box23860_2_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_2_gram17_run box23860_2_gram17_left_eq box23860_2_gram17_right_eq box23860_2_gram18_checked box23860_2_gram19_checked

private def box23860_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_2_gram16_right.bind (run row23860Orientation.signs 16 0xb21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_2_gram24_run0 : Option (Grid 12) := box23860_2_gram24_run0Rows.map Grid.ofRows
private theorem box23860_2_gram24_run0_eq : (box23860_2_gram16_right.bind (run row23860Orientation.signs 16 0xb21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051)) = box23860_2_gram24_run0 := by decide +kernel

private theorem box23860_2_gram24_run : box23860_2_gram16_right.bind (run row23860Orientation.signs 16 0xb21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051) = box23860_2_gram24_run0 :=
  box23860_2_gram24_run0_eq

def box23860_2_gram24 : Tree 12 := .close 16 0xb21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051
private theorem box23860_2_gram24_checked : box23860_2_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box23860_2_gram24_run (by decide +kernel)

def box23860_2_gram16 : Tree 12 := .split 8 0x50212130321073857532213032107385 1 11 (156926711306594) box23860_2_gram17 box23860_2_gram24
private theorem box23860_2_gram16_checked : box23860_2_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_2_gram16_run box23860_2_gram16_left_eq box23860_2_gram16_right_eq box23860_2_gram17_checked box23860_2_gram24_checked

def box23860_2_gram0 : Tree 12 := .split 10 0x2153213032102153213032102153213032102153 1 11 (109511385614276) box23860_2_gram1 box23860_2_gram16
private theorem box23860_2_gram0_checked : box23860_2_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_2_start = true :=
  Tree.checkToFrom_split_eq box23860_2_gram0_run box23860_2_gram0_left_eq box23860_2_gram0_right_eq box23860_2_gram1_checked box23860_2_gram16_checked

def box23860_2 : CoherenceTree 12 := .box box23860_2_gram0

theorem box23860_2_checked : box23860_2.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (204157319045446, 204342036998912) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204342036998912)) (t := box23860_2_gram0)
    box23860_2_start_eq box23860_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
