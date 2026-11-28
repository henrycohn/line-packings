module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23860_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (203787883138514, 203972601091980)))).map Grid.toRows)
private def box23860_0_start : Option (Grid 12) := box23860_0_startRows.map Grid.ofRows
private theorem box23860_0_start_eq : (some (angleStart row23860Pattern row23860Cuts (203787883138514, 203972601091980))) = box23860_0_start := by decide +kernel

private def box23860_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_start.bind (run row23860Orientation.signs 3 0x215321303210))).map Grid.toRows)
private def box23860_0_gram0_run0 : Option (Grid 12) := box23860_0_gram0_run0Rows.map Grid.ofRows
private theorem box23860_0_gram0_run0_eq : (box23860_0_start.bind (run row23860Orientation.signs 3 0x215321303210)) = box23860_0_gram0_run0 := by decide +kernel

private theorem box23860_0_gram0_run : box23860_0_start.bind (run row23860Orientation.signs 3 0x215321303210) = box23860_0_gram0_run0 :=
  box23860_0_gram0_run0_eq

private def box23860_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram0_run0 0 0 1 11 (108791239582945) false).map Grid.toRows)
private def box23860_0_gram0_left : Option (Grid 12) := box23860_0_gram0_leftRows.map Grid.ofRows
private theorem box23860_0_gram0_left_eq : splitChild? row23860Orientation.signs box23860_0_gram0_run0 0 0 1 11 (108791239582945) false = box23860_0_gram0_left := by decide +kernel

private def box23860_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram0_run0 0 0 1 11 (108791239582945) true).map Grid.toRows)
private def box23860_0_gram0_right : Option (Grid 12) := box23860_0_gram0_rightRows.map Grid.ofRows
private theorem box23860_0_gram0_right_eq : splitChild? row23860Orientation.signs box23860_0_gram0_run0 0 0 1 11 (108791239582945) true = box23860_0_gram0_right := by decide +kernel

private def box23860_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram0_left.bind (run row23860Orientation.signs 17 0x50212130321073852153753221303210738521537532213032107385215321303210))).map Grid.toRows)
private def box23860_0_gram1_run0 : Option (Grid 12) := box23860_0_gram1_run0Rows.map Grid.ofRows
private theorem box23860_0_gram1_run0_eq : (box23860_0_gram0_left.bind (run row23860Orientation.signs 17 0x50212130321073852153753221303210738521537532213032107385215321303210)) = box23860_0_gram1_run0 := by decide +kernel

private theorem box23860_0_gram1_run : box23860_0_gram0_left.bind (run row23860Orientation.signs 17 0x50212130321073852153753221303210738521537532213032107385215321303210) = box23860_0_gram1_run0 :=
  box23860_0_gram1_run0_eq

private def box23860_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram1_run0 0 0 1 11 (61200558828427) false).map Grid.toRows)
private def box23860_0_gram1_left : Option (Grid 12) := box23860_0_gram1_leftRows.map Grid.ofRows
private theorem box23860_0_gram1_left_eq : splitChild? row23860Orientation.signs box23860_0_gram1_run0 0 0 1 11 (61200558828427) false = box23860_0_gram1_left := by decide +kernel

private def box23860_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram1_run0 0 0 1 11 (61200558828427) true).map Grid.toRows)
private def box23860_0_gram1_right : Option (Grid 12) := box23860_0_gram1_rightRows.map Grid.ofRows
private theorem box23860_0_gram1_right_eq : splitChild? row23860Orientation.signs box23860_0_gram1_run0 0 0 1 11 (61200558828427) true = box23860_0_gram1_right := by decide +kernel

private def box23860_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram1_left.bind (run row23860Orientation.signs 32 0x94a797a4975395439532753274329231432194603240213074a994a7738597a49753425321539543604295327532743254b1405192314321502194609160324021307385b154619342532153914363426042753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251))).map Grid.toRows)
private def box23860_0_gram2_run0 : Option (Grid 12) := box23860_0_gram2_run0Rows.map Grid.ofRows
private theorem box23860_0_gram2_run0_eq : (box23860_0_gram1_left.bind (run row23860Orientation.signs 32 0x94a797a4975395439532753274329231432194603240213074a994a7738597a49753425321539543604295327532743254b1405192314321502194609160324021307385b154619342532153914363426042753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251)) = box23860_0_gram2_run0 := by decide +kernel

private def box23860_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram2_run0.bind (run row23860Orientation.signs 32 0x94a797a4975395439532753274329231432194603240213074a994a7738597a49753425321539543604295327532743254b1405192314321502194609160324021307385))).map Grid.toRows)
private def box23860_0_gram2_run32 : Option (Grid 12) := box23860_0_gram2_run32Rows.map Grid.ofRows
private theorem box23860_0_gram2_run32_eq : (box23860_0_gram2_run0.bind (run row23860Orientation.signs 32 0x94a797a4975395439532753274329231432194603240213074a994a7738597a49753425321539543604295327532743254b1405192314321502194609160324021307385)) = box23860_0_gram2_run32 := by decide +kernel

private def box23860_0_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram2_run32.bind (run row23860Orientation.signs 2 0x94a797a4))).map Grid.toRows)
private def box23860_0_gram2_run64 : Option (Grid 12) := box23860_0_gram2_run64Rows.map Grid.ofRows
private theorem box23860_0_gram2_run64_eq : (box23860_0_gram2_run32.bind (run row23860Orientation.signs 2 0x94a797a4)) = box23860_0_gram2_run64 := by decide +kernel

private theorem box23860_0_gram2_run : box23860_0_gram1_left.bind (run row23860Orientation.signs 66 0x94a797a4975395439532753274329231432194603240213074a994a7738597a49753425321539543604295327532743254b1405192314321502194609160324021307385b154619342532153914363426042753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251) = box23860_0_gram2_run64 :=
  run_from_eq row23860Orientation.signs 32 34 0x94a797a4975395439532753274329231432194603240213074a994a7738597a49753425321539543604295327532743254b1405192314321502194609160324021307385b154619342532153914363426042753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251 box23860_0_gram2_run0_eq (run_from_eq row23860Orientation.signs 32 2 0x94a797a4975395439532753274329231432194603240213074a994a7738597a49753425321539543604295327532743254b1405192314321502194609160324021307385 box23860_0_gram2_run32_eq (box23860_0_gram2_run64_eq))

def box23860_0_gram2 : Tree 12 := .close 66 0x94a797a4975395439532753274329231432194603240213074a994a7738597a49753425321539543604295327532743254b1405192314321502194609160324021307385b154619342532153914363426042753254b14051432150219460324021307385b15442532153753254b143213240b154425354b1432142b561b4b15454b1b251
private theorem box23860_0_gram2_checked : box23860_0_gram2.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box23860_0_gram2_run (by decide +kernel)

private def box23860_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram1_right.bind (run row23860Orientation.signs 2 0x845154b1))).map Grid.toRows)
private def box23860_0_gram3_run0 : Option (Grid 12) := box23860_0_gram3_run0Rows.map Grid.ofRows
private theorem box23860_0_gram3_run0_eq : (box23860_0_gram1_right.bind (run row23860Orientation.signs 2 0x845154b1)) = box23860_0_gram3_run0 := by decide +kernel

private theorem box23860_0_gram3_run : box23860_0_gram1_right.bind (run row23860Orientation.signs 2 0x845154b1) = box23860_0_gram3_run0 :=
  box23860_0_gram3_run0_eq

private def box23860_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram3_run0 0 0 0 5 (162502743195118) false).map Grid.toRows)
private def box23860_0_gram3_left : Option (Grid 12) := box23860_0_gram3_leftRows.map Grid.ofRows
private theorem box23860_0_gram3_left_eq : splitChild? row23860Orientation.signs box23860_0_gram3_run0 0 0 0 5 (162502743195118) false = box23860_0_gram3_left := by decide +kernel

private def box23860_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram3_run0 0 0 0 5 (162502743195118) true).map Grid.toRows)
private def box23860_0_gram3_right : Option (Grid 12) := box23860_0_gram3_rightRows.map Grid.ofRows
private theorem box23860_0_gram3_right_eq : splitChild? row23860Orientation.signs box23860_0_gram3_run0 0 0 0 5 (162502743195118) true = box23860_0_gram3_right := by decide +kernel

private def box23860_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram3_left.bind (run row23860Orientation.signs 32 0x7420421074a994a797a497537453705395629532753270324051923143215021946092604260916021506140213053104310321061b573856052753240515021215065405310))).map Grid.toRows)
private def box23860_0_gram4_run0 : Option (Grid 12) := box23860_0_gram4_run0Rows.map Grid.ofRows
private theorem box23860_0_gram4_run0_eq : (box23860_0_gram3_left.bind (run row23860Orientation.signs 32 0x7420421074a994a797a497537453705395629532753270324051923143215021946092604260916021506140213053104310321061b573856052753240515021215065405310)) = box23860_0_gram4_run0 := by decide +kernel

private def box23860_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram4_run0.bind (run row23860Orientation.signs 3 0x7420421074a9))).map Grid.toRows)
private def box23860_0_gram4_run32 : Option (Grid 12) := box23860_0_gram4_run32Rows.map Grid.ofRows
private theorem box23860_0_gram4_run32_eq : (box23860_0_gram4_run0.bind (run row23860Orientation.signs 3 0x7420421074a9)) = box23860_0_gram4_run32 := by decide +kernel

private theorem box23860_0_gram4_run : box23860_0_gram3_left.bind (run row23860Orientation.signs 35 0x7420421074a994a797a497537453705395629532753270324051923143215021946092604260916021506140213053104310321061b573856052753240515021215065405310) = box23860_0_gram4_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x7420421074a994a797a497537453705395629532753270324051923143215021946092604260916021506140213053104310321061b573856052753240515021215065405310 box23860_0_gram4_run0_eq (box23860_0_gram4_run32_eq)

def box23860_0_gram4 : Tree 12 := .close 35 0x7420421074a994a797a497537453705395629532753270324051923143215021946092604260916021506140213053104310321061b573856052753240515021215065405310
private theorem box23860_0_gram4_checked : box23860_0_gram4.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box23860_0_gram4_run (by decide +kernel)

private def box23860_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram3_right.bind (run row23860Orientation.signs 25 0x7385425121303210215375322130321073852153753221303210738521537532213032107385215375322130321021535310))).map Grid.toRows)
private def box23860_0_gram5_run0 : Option (Grid 12) := box23860_0_gram5_run0Rows.map Grid.ofRows
private theorem box23860_0_gram5_run0_eq : (box23860_0_gram3_right.bind (run row23860Orientation.signs 25 0x7385425121303210215375322130321073852153753221303210738521537532213032107385215375322130321021535310)) = box23860_0_gram5_run0 := by decide +kernel

private theorem box23860_0_gram5_run : box23860_0_gram3_right.bind (run row23860Orientation.signs 25 0x7385425121303210215375322130321073852153753221303210738521537532213032107385215375322130321021535310) = box23860_0_gram5_run0 :=
  box23860_0_gram5_run0_eq

private def box23860_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram5_run0 0 0 1 11 (84995899205686) false).map Grid.toRows)
private def box23860_0_gram5_left : Option (Grid 12) := box23860_0_gram5_leftRows.map Grid.ofRows
private theorem box23860_0_gram5_left_eq : splitChild? row23860Orientation.signs box23860_0_gram5_run0 0 0 1 11 (84995899205686) false = box23860_0_gram5_left := by decide +kernel

private def box23860_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram5_run0 0 0 1 11 (84995899205686) true).map Grid.toRows)
private def box23860_0_gram5_right : Option (Grid 12) := box23860_0_gram5_rightRows.map Grid.ofRows
private theorem box23860_0_gram5_right_eq : splitChild? row23860Orientation.signs box23860_0_gram5_run0 0 0 1 11 (84995899205686) true = box23860_0_gram5_right := by decide +kernel

private def box23860_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram5_left.bind (run row23860Orientation.signs 10 0x94607385753240514321738543854253753254b1))).map Grid.toRows)
private def box23860_0_gram6_run0 : Option (Grid 12) := box23860_0_gram6_run0Rows.map Grid.ofRows
private theorem box23860_0_gram6_run0_eq : (box23860_0_gram5_left.bind (run row23860Orientation.signs 10 0x94607385753240514321738543854253753254b1)) = box23860_0_gram6_run0 := by decide +kernel

private theorem box23860_0_gram6_run : box23860_0_gram5_left.bind (run row23860Orientation.signs 10 0x94607385753240514321738543854253753254b1) = box23860_0_gram6_run0 :=
  box23860_0_gram6_run0_eq

private def box23860_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram6_run0 0 0 0 5 (183237672143549) false).map Grid.toRows)
private def box23860_0_gram6_left : Option (Grid 12) := box23860_0_gram6_leftRows.map Grid.ofRows
private theorem box23860_0_gram6_left_eq : splitChild? row23860Orientation.signs box23860_0_gram6_run0 0 0 0 5 (183237672143549) false = box23860_0_gram6_left := by decide +kernel

private def box23860_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram6_run0 0 0 0 5 (183237672143549) true).map Grid.toRows)
private def box23860_0_gram6_right : Option (Grid 12) := box23860_0_gram6_rightRows.map Grid.ofRows
private theorem box23860_0_gram6_right_eq : splitChild? row23860Orientation.signs box23860_0_gram6_run0 0 0 0 5 (183237672143549) true = box23860_0_gram6_right := by decide +kernel

private def box23860_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram6_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753745395627532923194606540321074a994a7738597a4975374532153956260527532923191b0b960946065402130321073852153605275324351b0514051654095305310))).map Grid.toRows)
private def box23860_0_gram7_run0 : Option (Grid 12) := box23860_0_gram7_run0Rows.map Grid.ofRows
private theorem box23860_0_gram7_run0_eq : (box23860_0_gram6_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753745395627532923194606540321074a994a7738597a4975374532153956260527532923191b0b960946065402130321073852153605275324351b0514051654095305310)) = box23860_0_gram7_run0 := by decide +kernel

private def box23860_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram7_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975374539562))).map Grid.toRows)
private def box23860_0_gram7_run32 : Option (Grid 12) := box23860_0_gram7_run32Rows.map Grid.ofRows
private theorem box23860_0_gram7_run32_eq : (box23860_0_gram7_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975374539562)) = box23860_0_gram7_run32 := by decide +kernel

private theorem box23860_0_gram7_run : box23860_0_gram6_left.bind (run row23860Orientation.signs 38 0x74a994a797a49753745395627532923194606540321074a994a7738597a4975374532153956260527532923191b0b960946065402130321073852153605275324351b0514051654095305310) = box23860_0_gram7_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x74a994a797a49753745395627532923194606540321074a994a7738597a4975374532153956260527532923191b0b960946065402130321073852153605275324351b0514051654095305310 box23860_0_gram7_run0_eq (box23860_0_gram7_run32_eq)

def box23860_0_gram7 : Tree 12 := .close 38 0x74a994a797a49753745395627532923194606540321074a994a7738597a4975374532153956260527532923191b0b960946065402130321073852153605275324351b0514051654095305310
private theorem box23860_0_gram7_checked : box23860_0_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box23860_0_gram7_run (by decide +kernel)

private def box23860_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram6_right.bind (run row23860Orientation.signs 32 0xa97474939473745397434372734275327432324074a994a7738597a44273975374537532321074a994a7738597a497537453425321537532321074a994a7738597a497537453215395437532953191b0b9609460321094a7738597a497537453215395434351b0514051215095305310))).map Grid.toRows)
private def box23860_0_gram8_run0 : Option (Grid 12) := box23860_0_gram8_run0Rows.map Grid.ofRows
private theorem box23860_0_gram8_run0_eq : (box23860_0_gram6_right.bind (run row23860Orientation.signs 32 0xa97474939473745397434372734275327432324074a994a7738597a44273975374537532321074a994a7738597a497537453425321537532321074a994a7738597a497537453215395437532953191b0b9609460321094a7738597a497537453215395434351b0514051215095305310)) = box23860_0_gram8_run0 := by decide +kernel

private def box23860_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram8_run0.bind (run row23860Orientation.signs 24 0xa97474939473745397434372734275327432324074a994a7738597a44273975374537532321074a994a7738597a49753))).map Grid.toRows)
private def box23860_0_gram8_run32 : Option (Grid 12) := box23860_0_gram8_run32Rows.map Grid.ofRows
private theorem box23860_0_gram8_run32_eq : (box23860_0_gram8_run0.bind (run row23860Orientation.signs 24 0xa97474939473745397434372734275327432324074a994a7738597a44273975374537532321074a994a7738597a49753)) = box23860_0_gram8_run32 := by decide +kernel

private theorem box23860_0_gram8_run : box23860_0_gram6_right.bind (run row23860Orientation.signs 56 0xa97474939473745397434372734275327432324074a994a7738597a44273975374537532321074a994a7738597a497537453425321537532321074a994a7738597a497537453215395437532953191b0b9609460321094a7738597a497537453215395434351b0514051215095305310) = box23860_0_gram8_run32 :=
  run_from_eq row23860Orientation.signs 32 24 0xa97474939473745397434372734275327432324074a994a7738597a44273975374537532321074a994a7738597a497537453425321537532321074a994a7738597a497537453215395437532953191b0b9609460321094a7738597a497537453215395434351b0514051215095305310 box23860_0_gram8_run0_eq (box23860_0_gram8_run32_eq)

def box23860_0_gram8 : Tree 12 := .close 56 0xa97474939473745397434372734275327432324074a994a7738597a44273975374537532321074a994a7738597a497537453425321537532321074a994a7738597a497537453215395437532953191b0b9609460321094a7738597a497537453215395434351b0514051215095305310
private theorem box23860_0_gram8_checked : box23860_0_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box23860_0_gram8_run (by decide +kernel)

def box23860_0_gram6 : Tree 12 := .split 10 0x94607385753240514321738543854253753254b1 0 5 (183237672143549) box23860_0_gram7 box23860_0_gram8
private theorem box23860_0_gram6_checked : box23860_0_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_0_gram6_run box23860_0_gram6_left_eq box23860_0_gram6_right_eq box23860_0_gram7_checked box23860_0_gram8_checked

private def box23860_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram5_right.bind (run row23860Orientation.signs 7 0x73857532438140517385753254b1))).map Grid.toRows)
private def box23860_0_gram9_run0 : Option (Grid 12) := box23860_0_gram9_run0Rows.map Grid.ofRows
private theorem box23860_0_gram9_run0_eq : (box23860_0_gram5_right.bind (run row23860Orientation.signs 7 0x73857532438140517385753254b1)) = box23860_0_gram9_run0 := by decide +kernel

private theorem box23860_0_gram9_run : box23860_0_gram5_right.bind (run row23860Orientation.signs 7 0x73857532438140517385753254b1) = box23860_0_gram9_run0 :=
  box23860_0_gram9_run0_eq

private def box23860_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram9_run0 0 0 0 5 (183237672143549) false).map Grid.toRows)
private def box23860_0_gram9_left : Option (Grid 12) := box23860_0_gram9_leftRows.map Grid.ofRows
private theorem box23860_0_gram9_left_eq : splitChild? row23860Orientation.signs box23860_0_gram9_run0 0 0 0 5 (183237672143549) false = box23860_0_gram9_left := by decide +kernel

private def box23860_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram9_run0 0 0 0 5 (183237672143549) true).map Grid.toRows)
private def box23860_0_gram9_right : Option (Grid 12) := box23860_0_gram9_rightRows.map Grid.ofRows
private theorem box23860_0_gram9_right_eq : splitChild? row23860Orientation.signs box23860_0_gram9_run0 0 0 0 5 (183237672143549) true = box23860_0_gram9_right := by decide +kernel

private def box23860_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram9_left.bind (run row23860Orientation.signs 32 0x4397739597a474539460974074a994a7738597a4975374537053956275327032923164b094609160614021304310321061b573852153605275324351b0514051654095305310))).map Grid.toRows)
private def box23860_0_gram10_run0 : Option (Grid 12) := box23860_0_gram10_run0Rows.map Grid.ofRows
private theorem box23860_0_gram10_run0_eq : (box23860_0_gram9_left.bind (run row23860Orientation.signs 32 0x4397739597a474539460974074a994a7738597a4975374537053956275327032923164b094609160614021304310321061b573852153605275324351b0514051654095305310)) = box23860_0_gram10_run0 := by decide +kernel

private def box23860_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram10_run0.bind (run row23860Orientation.signs 3 0x4397739597a4))).map Grid.toRows)
private def box23860_0_gram10_run32 : Option (Grid 12) := box23860_0_gram10_run32Rows.map Grid.ofRows
private theorem box23860_0_gram10_run32_eq : (box23860_0_gram10_run0.bind (run row23860Orientation.signs 3 0x4397739597a4)) = box23860_0_gram10_run32 := by decide +kernel

private theorem box23860_0_gram10_run : box23860_0_gram9_left.bind (run row23860Orientation.signs 35 0x4397739597a474539460974074a994a7738597a4975374537053956275327032923164b094609160614021304310321061b573852153605275324351b0514051654095305310) = box23860_0_gram10_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x4397739597a474539460974074a994a7738597a4975374537053956275327032923164b094609160614021304310321061b573852153605275324351b0514051654095305310 box23860_0_gram10_run0_eq (box23860_0_gram10_run32_eq)

def box23860_0_gram10 : Tree 12 := .close 35 0x4397739597a474539460974074a994a7738597a4975374537053956275327032923164b094609160614021304310321061b573852153605275324351b0514051654095305310
private theorem box23860_0_gram10_checked : box23860_0_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box23860_0_gram10_run (by decide +kernel)

private def box23860_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram9_right.bind (run row23860Orientation.signs 18 0x73857532321073852153753232102153954194b091b0b96032104351b051215095305310))).map Grid.toRows)
private def box23860_0_gram11_run0 : Option (Grid 12) := box23860_0_gram11_run0Rows.map Grid.ofRows
private theorem box23860_0_gram11_run0_eq : (box23860_0_gram9_right.bind (run row23860Orientation.signs 18 0x73857532321073852153753232102153954194b091b0b96032104351b051215095305310)) = box23860_0_gram11_run0 := by decide +kernel

private theorem box23860_0_gram11_run : box23860_0_gram9_right.bind (run row23860Orientation.signs 18 0x73857532321073852153753232102153954194b091b0b96032104351b051215095305310) = box23860_0_gram11_run0 :=
  box23860_0_gram11_run0_eq

private def box23860_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram11_run0 0 0 1 11 (96893569394315) false).map Grid.toRows)
private def box23860_0_gram11_left : Option (Grid 12) := box23860_0_gram11_leftRows.map Grid.ofRows
private theorem box23860_0_gram11_left_eq : splitChild? row23860Orientation.signs box23860_0_gram11_run0 0 0 1 11 (96893569394315) false = box23860_0_gram11_left := by decide +kernel

private def box23860_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram11_run0 0 0 1 11 (96893569394315) true).map Grid.toRows)
private def box23860_0_gram11_right : Option (Grid 12) := box23860_0_gram11_rightRows.map Grid.ofRows
private theorem box23860_0_gram11_right_eq : splitChild? row23860Orientation.signs box23860_0_gram11_run0 0 0 1 11 (96893569394315) true = box23860_0_gram11_right := by decide +kernel

private def box23860_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram11_left.bind (run row23860Orientation.signs 28 0x938773957385987597a498b397537453734243519541953194b091b0b960b94074a994a797a4975374534253753254b1b351b051954191b0))).map Grid.toRows)
private def box23860_0_gram12_run0 : Option (Grid 12) := box23860_0_gram12_run0Rows.map Grid.ofRows
private theorem box23860_0_gram12_run0_eq : (box23860_0_gram11_left.bind (run row23860Orientation.signs 28 0x938773957385987597a498b397537453734243519541953194b091b0b960b94074a994a797a4975374534253753254b1b351b051954191b0)) = box23860_0_gram12_run0 := by decide +kernel

private theorem box23860_0_gram12_run : box23860_0_gram11_left.bind (run row23860Orientation.signs 28 0x938773957385987597a498b397537453734243519541953194b091b0b960b94074a994a797a4975374534253753254b1b351b051954191b0) = box23860_0_gram12_run0 :=
  box23860_0_gram12_run0_eq

def box23860_0_gram12 : Tree 12 := .close 28 0x938773957385987597a498b397537453734243519541953194b091b0b960b94074a994a797a4975374534253753254b1b351b051954191b0
private theorem box23860_0_gram12_checked : box23860_0_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box23860_0_gram12_run (by decide +kernel)

private def box23860_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram11_right.bind (run row23860Orientation.signs 17 0x94a797a4975374534351954194b091b0b96094a7738597a497537453753254b1b051))).map Grid.toRows)
private def box23860_0_gram13_run0 : Option (Grid 12) := box23860_0_gram13_run0Rows.map Grid.ofRows
private theorem box23860_0_gram13_run0_eq : (box23860_0_gram11_right.bind (run row23860Orientation.signs 17 0x94a797a4975374534351954194b091b0b96094a7738597a497537453753254b1b051)) = box23860_0_gram13_run0 := by decide +kernel

private theorem box23860_0_gram13_run : box23860_0_gram11_right.bind (run row23860Orientation.signs 17 0x94a797a4975374534351954194b091b0b96094a7738597a497537453753254b1b051) = box23860_0_gram13_run0 :=
  box23860_0_gram13_run0_eq

def box23860_0_gram13 : Tree 12 := .close 17 0x94a797a4975374534351954194b091b0b96094a7738597a497537453753254b1b051
private theorem box23860_0_gram13_checked : box23860_0_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box23860_0_gram13_run (by decide +kernel)

def box23860_0_gram11 : Tree 12 := .split 18 0x73857532321073852153753232102153954194b091b0b96032104351b051215095305310 1 11 (96893569394315) box23860_0_gram12 box23860_0_gram13
private theorem box23860_0_gram11_checked : box23860_0_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box23860_0_gram11_run box23860_0_gram11_left_eq box23860_0_gram11_right_eq box23860_0_gram12_checked box23860_0_gram13_checked

def box23860_0_gram9 : Tree 12 := .split 7 0x73857532438140517385753254b1 0 5 (183237672143549) box23860_0_gram10 box23860_0_gram11
private theorem box23860_0_gram9_checked : box23860_0_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_0_gram9_run box23860_0_gram9_left_eq box23860_0_gram9_right_eq box23860_0_gram10_checked box23860_0_gram11_checked

def box23860_0_gram5 : Tree 12 := .split 25 0x7385425121303210215375322130321073852153753221303210738521537532213032107385215375322130321021535310 1 11 (84995899205686) box23860_0_gram6 box23860_0_gram9
private theorem box23860_0_gram5_checked : box23860_0_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_0_gram5_run box23860_0_gram5_left_eq box23860_0_gram5_right_eq box23860_0_gram6_checked box23860_0_gram9_checked

def box23860_0_gram3 : Tree 12 := .split 2 0x845154b1 0 5 (162502743195118) box23860_0_gram4 box23860_0_gram5
private theorem box23860_0_gram3_checked : box23860_0_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_0_gram3_run box23860_0_gram3_left_eq box23860_0_gram3_right_eq box23860_0_gram4_checked box23860_0_gram5_checked

def box23860_0_gram1 : Tree 12 := .split 17 0x50212130321073852153753221303210738521537532213032107385215321303210 1 11 (61200558828427) box23860_0_gram2 box23860_0_gram3
private theorem box23860_0_gram1_checked : box23860_0_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_0_gram1_run box23860_0_gram1_left_eq box23860_0_gram1_right_eq box23860_0_gram2_checked box23860_0_gram3_checked

private def box23860_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram0_right.bind (run row23860Orientation.signs 12 0x321073852153502121303210215321303210215321303210))).map Grid.toRows)
private def box23860_0_gram14_run0 : Option (Grid 12) := box23860_0_gram14_run0Rows.map Grid.ofRows
private theorem box23860_0_gram14_run0_eq : (box23860_0_gram0_right.bind (run row23860Orientation.signs 12 0x321073852153502121303210215321303210215321303210)) = box23860_0_gram14_run0 := by decide +kernel

private theorem box23860_0_gram14_run : box23860_0_gram0_right.bind (run row23860Orientation.signs 12 0x321073852153502121303210215321303210215321303210) = box23860_0_gram14_run0 :=
  box23860_0_gram14_run0_eq

private def box23860_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram14_run0 0 0 1 11 (156381920337462) false).map Grid.toRows)
private def box23860_0_gram14_left : Option (Grid 12) := box23860_0_gram14_leftRows.map Grid.ofRows
private theorem box23860_0_gram14_left_eq : splitChild? row23860Orientation.signs box23860_0_gram14_run0 0 0 1 11 (156381920337462) false = box23860_0_gram14_left := by decide +kernel

private def box23860_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram14_run0 0 0 1 11 (156381920337462) true).map Grid.toRows)
private def box23860_0_gram14_right : Option (Grid 12) := box23860_0_gram14_rightRows.map Grid.ofRows
private theorem box23860_0_gram14_right_eq : splitChild? row23860Orientation.signs box23860_0_gram14_run0 0 0 1 11 (156381920337462) true = box23860_0_gram14_right := by decide +kernel

private def box23860_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram14_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051))).map Grid.toRows)
private def box23860_0_gram15_run0 : Option (Grid 12) := box23860_0_gram15_run0Rows.map Grid.ofRows
private theorem box23860_0_gram15_run0_eq : (box23860_0_gram14_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051)) = box23860_0_gram15_run0 := by decide +kernel

private theorem box23860_0_gram15_run : box23860_0_gram14_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051) = box23860_0_gram15_run0 :=
  box23860_0_gram15_run0_eq

private def box23860_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram15_run0 0 0 0 5 (162502743195118) false).map Grid.toRows)
private def box23860_0_gram15_left : Option (Grid 12) := box23860_0_gram15_leftRows.map Grid.ofRows
private theorem box23860_0_gram15_left_eq : splitChild? row23860Orientation.signs box23860_0_gram15_run0 0 0 0 5 (162502743195118) false = box23860_0_gram15_left := by decide +kernel

private def box23860_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram15_run0 0 0 0 5 (162502743195118) true).map Grid.toRows)
private def box23860_0_gram15_right : Option (Grid 12) := box23860_0_gram15_rightRows.map Grid.ofRows
private theorem box23860_0_gram15_right_eq : splitChild? row23860Orientation.signs box23860_0_gram15_run0 0 0 0 5 (162502743195118) true = box23860_0_gram15_right := by decide +kernel

private def box23860_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram15_left.bind (run row23860Orientation.signs 21 0x94a797a49753745375324321956094604260654021303210738560527532425140515460215065405310))).map Grid.toRows)
private def box23860_0_gram16_run0 : Option (Grid 12) := box23860_0_gram16_run0Rows.map Grid.ofRows
private theorem box23860_0_gram16_run0_eq : (box23860_0_gram15_left.bind (run row23860Orientation.signs 21 0x94a797a49753745375324321956094604260654021303210738560527532425140515460215065405310)) = box23860_0_gram16_run0 := by decide +kernel

private theorem box23860_0_gram16_run : box23860_0_gram15_left.bind (run row23860Orientation.signs 21 0x94a797a49753745375324321956094604260654021303210738560527532425140515460215065405310) = box23860_0_gram16_run0 :=
  box23860_0_gram16_run0_eq

def box23860_0_gram16 : Tree 12 := .close 21 0x94a797a49753745375324321956094604260654021303210738560527532425140515460215065405310
private theorem box23860_0_gram16_checked : box23860_0_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box23860_0_gram16_run (by decide +kernel)

private def box23860_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram15_right.bind (run row23860Orientation.signs 32 0x738575322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753261b565405310))).map Grid.toRows)
private def box23860_0_gram17_run0 : Option (Grid 12) := box23860_0_gram17_run0Rows.map Grid.ofRows
private theorem box23860_0_gram17_run0_eq : (box23860_0_gram15_right.bind (run row23860Orientation.signs 32 0x738575322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753261b565405310)) = box23860_0_gram17_run0 := by decide +kernel

private def box23860_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram17_run0.bind (run row23860Orientation.signs 8 0x73857532213032107385215375322130))).map Grid.toRows)
private def box23860_0_gram17_run32 : Option (Grid 12) := box23860_0_gram17_run32Rows.map Grid.ofRows
private theorem box23860_0_gram17_run32_eq : (box23860_0_gram17_run0.bind (run row23860Orientation.signs 8 0x73857532213032107385215375322130)) = box23860_0_gram17_run32 := by decide +kernel

private theorem box23860_0_gram17_run : box23860_0_gram15_right.bind (run row23860Orientation.signs 40 0x738575322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753261b565405310) = box23860_0_gram17_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x738575322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753261b565405310 box23860_0_gram17_run0_eq (box23860_0_gram17_run32_eq)

private def box23860_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram17_run32 0 0 1 11 (132586579960203) false).map Grid.toRows)
private def box23860_0_gram17_left : Option (Grid 12) := box23860_0_gram17_leftRows.map Grid.ofRows
private theorem box23860_0_gram17_left_eq : splitChild? row23860Orientation.signs box23860_0_gram17_run32 0 0 1 11 (132586579960203) false = box23860_0_gram17_left := by decide +kernel

private def box23860_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram17_run32 0 0 1 11 (132586579960203) true).map Grid.toRows)
private def box23860_0_gram17_right : Option (Grid 12) := box23860_0_gram17_rightRows.map Grid.ofRows
private theorem box23860_0_gram17_right_eq : splitChild? row23860Orientation.signs box23860_0_gram17_run32 0 0 1 11 (132586579960203) true = box23860_0_gram17_right := by decide +kernel

private def box23860_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram17_left.bind (run row23860Orientation.signs 5 0x4251405143b054b1b051))).map Grid.toRows)
private def box23860_0_gram18_run0 : Option (Grid 12) := box23860_0_gram18_run0Rows.map Grid.ofRows
private theorem box23860_0_gram18_run0_eq : (box23860_0_gram17_left.bind (run row23860Orientation.signs 5 0x4251405143b054b1b051)) = box23860_0_gram18_run0 := by decide +kernel

private theorem box23860_0_gram18_run : box23860_0_gram17_left.bind (run row23860Orientation.signs 5 0x4251405143b054b1b051) = box23860_0_gram18_run0 :=
  box23860_0_gram18_run0_eq

private def box23860_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram18_run0 0 0 0 5 (183237672143549) false).map Grid.toRows)
private def box23860_0_gram18_left : Option (Grid 12) := box23860_0_gram18_leftRows.map Grid.ofRows
private theorem box23860_0_gram18_left_eq : splitChild? row23860Orientation.signs box23860_0_gram18_run0 0 0 0 5 (183237672143549) false = box23860_0_gram18_left := by decide +kernel

private def box23860_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_0_gram18_run0 0 0 0 5 (183237672143549) true).map Grid.toRows)
private def box23860_0_gram18_right : Option (Grid 12) := box23860_0_gram18_rightRows.map Grid.ofRows
private theorem box23860_0_gram18_right_eq : splitChild? row23860Orientation.signs box23860_0_gram18_run0 0 0 0 5 (183237672143549) true = box23860_0_gram18_right := by decide +kernel

private def box23860_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram18_left.bind (run row23860Orientation.signs 25 0x74a994a797a49753745395627532432194b092b0b96094604260213032107385b253215360527532b351b251b05165405310))).map Grid.toRows)
private def box23860_0_gram19_run0 : Option (Grid 12) := box23860_0_gram19_run0Rows.map Grid.ofRows
private theorem box23860_0_gram19_run0_eq : (box23860_0_gram18_left.bind (run row23860Orientation.signs 25 0x74a994a797a49753745395627532432194b092b0b96094604260213032107385b253215360527532b351b251b05165405310)) = box23860_0_gram19_run0 := by decide +kernel

private theorem box23860_0_gram19_run : box23860_0_gram18_left.bind (run row23860Orientation.signs 25 0x74a994a797a49753745395627532432194b092b0b96094604260213032107385b253215360527532b351b251b05165405310) = box23860_0_gram19_run0 :=
  box23860_0_gram19_run0_eq

def box23860_0_gram19 : Tree 12 := .close 25 0x74a994a797a49753745395627532432194b092b0b96094604260213032107385b253215360527532b351b251b05165405310
private theorem box23860_0_gram19_checked : box23860_0_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box23860_0_gram19_run (by decide +kernel)

private def box23860_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram18_right.bind (run row23860Orientation.signs 31 0x7543437273427532321074a994a7738597a497537453425321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310))).map Grid.toRows)
private def box23860_0_gram20_run0 : Option (Grid 12) := box23860_0_gram20_run0Rows.map Grid.ofRows
private theorem box23860_0_gram20_run0_eq : (box23860_0_gram18_right.bind (run row23860Orientation.signs 31 0x7543437273427532321074a994a7738597a497537453425321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310)) = box23860_0_gram20_run0 := by decide +kernel

private theorem box23860_0_gram20_run : box23860_0_gram18_right.bind (run row23860Orientation.signs 31 0x7543437273427532321074a994a7738597a497537453425321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310) = box23860_0_gram20_run0 :=
  box23860_0_gram20_run0_eq

def box23860_0_gram20 : Tree 12 := .close 31 0x7543437273427532321074a994a7738597a497537453425321539562753294b092b0b96032107385b2532153b261b3514351b251b0512150654095305310
private theorem box23860_0_gram20_checked : box23860_0_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box23860_0_gram20_run (by decide +kernel)

def box23860_0_gram18 : Tree 12 := .split 5 0x4251405143b054b1b051 0 5 (183237672143549) box23860_0_gram19 box23860_0_gram20
private theorem box23860_0_gram18_checked : box23860_0_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box23860_0_gram18_run box23860_0_gram18_left_eq box23860_0_gram18_right_eq box23860_0_gram19_checked box23860_0_gram20_checked

private def box23860_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram17_right.bind (run row23860Orientation.signs 32 0xb174b7647654b753745365b2437275327132b2614231b321432164b0321074a994a761b521b5738571b497a497537453b25321539562b3527532b261b061b321432194b043b092b0426095406540321061b521b57385b253215365b295627532b26143514251405194b092b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051))).map Grid.toRows)
private def box23860_0_gram21_run0 : Option (Grid 12) := box23860_0_gram21_run0Rows.map Grid.ofRows
private theorem box23860_0_gram21_run0_eq : (box23860_0_gram17_right.bind (run row23860Orientation.signs 32 0xb174b7647654b753745365b2437275327132b2614231b321432164b0321074a994a761b521b5738571b497a497537453b25321539562b3527532b261b061b321432194b043b092b0426095406540321061b521b57385b253215365b295627532b26143514251405194b092b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051)) = box23860_0_gram21_run0 := by decide +kernel

private def box23860_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram21_run0.bind (run row23860Orientation.signs 32 0xb174b7647654b753745365b2437275327132b2614231b321432164b0321074a994a761b521b5738571b497a497537453b25321539562b3527532b261b061b321432194b043b092b0))).map Grid.toRows)
private def box23860_0_gram21_run32 : Option (Grid 12) := box23860_0_gram21_run32Rows.map Grid.ofRows
private theorem box23860_0_gram21_run32_eq : (box23860_0_gram21_run0.bind (run row23860Orientation.signs 32 0xb174b7647654b753745365b2437275327132b2614231b321432164b0321074a994a761b521b5738571b497a497537453b25321539562b3527532b261b061b321432194b043b092b0)) = box23860_0_gram21_run32 := by decide +kernel

private def box23860_0_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram21_run32.bind (run row23860Orientation.signs 4 0xb174b7647654b753))).map Grid.toRows)
private def box23860_0_gram21_run64 : Option (Grid 12) := box23860_0_gram21_run64Rows.map Grid.ofRows
private theorem box23860_0_gram21_run64_eq : (box23860_0_gram21_run32.bind (run row23860Orientation.signs 4 0xb174b7647654b753)) = box23860_0_gram21_run64 := by decide +kernel

private theorem box23860_0_gram21_run : box23860_0_gram17_right.bind (run row23860Orientation.signs 68 0xb174b7647654b753745365b2437275327132b2614231b321432164b0321074a994a761b521b5738571b497a497537453b25321539562b3527532b261b061b321432194b043b092b0426095406540321061b521b57385b253215365b295627532b26143514251405194b092b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051) = box23860_0_gram21_run64 :=
  run_from_eq row23860Orientation.signs 32 36 0xb174b7647654b753745365b2437275327132b2614231b321432164b0321074a994a761b521b5738571b497a497537453b25321539562b3527532b261b061b321432194b043b092b0426095406540321061b521b57385b253215365b295627532b26143514251405194b092b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051 box23860_0_gram21_run0_eq (run_from_eq row23860Orientation.signs 32 4 0xb174b7647654b753745365b2437275327132b2614231b321432164b0321074a994a761b521b5738571b497a497537453b25321539562b3527532b261b061b321432194b043b092b0 box23860_0_gram21_run32_eq (box23860_0_gram21_run64_eq))

def box23860_0_gram21 : Tree 12 := .close 68 0xb174b7647654b753745365b2437275327132b2614231b321432164b0321074a994a761b521b5738571b497a497537453b25321539562b3527532b261b061b321432194b043b092b0426095406540321061b521b57385b253215365b295627532b26143514251405194b092b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051
private theorem box23860_0_gram21_checked : box23860_0_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box23860_0_gram21_run (by decide +kernel)

def box23860_0_gram17 : Tree 12 := .split 40 0x738575322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753261b565405310 1 11 (132586579960203) box23860_0_gram18 box23860_0_gram21
private theorem box23860_0_gram17_checked : box23860_0_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box23860_0_gram17_run box23860_0_gram17_left_eq box23860_0_gram17_right_eq box23860_0_gram18_checked box23860_0_gram21_checked

def box23860_0_gram15 : Tree 12 := .split 8 0x95b6b960b06161b561b0654054b1b051 0 5 (162502743195118) box23860_0_gram16 box23860_0_gram17
private theorem box23860_0_gram15_checked : box23860_0_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box23860_0_gram15_run box23860_0_gram15_left_eq box23860_0_gram15_right_eq box23860_0_gram16_checked box23860_0_gram17_checked

private def box23860_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_0_gram14_right.bind (run row23860Orientation.signs 23 0x62b5b25365b2b3626352b3215321321021b5b265b25365b2b32121b0b120321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_0_gram22_run0 : Option (Grid 12) := box23860_0_gram22_run0Rows.map Grid.ofRows
private theorem box23860_0_gram22_run0_eq : (box23860_0_gram14_right.bind (run row23860Orientation.signs 23 0x62b5b25365b2b3626352b3215321321021b5b265b25365b2b32121b0b120321021b5b26565b2b062b253b351b051)) = box23860_0_gram22_run0 := by decide +kernel

private theorem box23860_0_gram22_run : box23860_0_gram14_right.bind (run row23860Orientation.signs 23 0x62b5b25365b2b3626352b3215321321021b5b265b25365b2b32121b0b120321021b5b26565b2b062b253b351b051) = box23860_0_gram22_run0 :=
  box23860_0_gram22_run0_eq

def box23860_0_gram22 : Tree 12 := .close 23 0x62b5b25365b2b3626352b3215321321021b5b265b25365b2b32121b0b120321021b5b26565b2b062b253b351b051
private theorem box23860_0_gram22_checked : box23860_0_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box23860_0_gram22_run (by decide +kernel)

def box23860_0_gram14 : Tree 12 := .split 12 0x321073852153502121303210215321303210215321303210 1 11 (156381920337462) box23860_0_gram15 box23860_0_gram22
private theorem box23860_0_gram14_checked : box23860_0_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_0_gram14_run box23860_0_gram14_left_eq box23860_0_gram14_right_eq box23860_0_gram15_checked box23860_0_gram22_checked

def box23860_0_gram0 : Tree 12 := .split 3 0x215321303210 1 11 (108791239582945) box23860_0_gram1 box23860_0_gram14
private theorem box23860_0_gram0_checked : box23860_0_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_0_start = true :=
  Tree.checkToFrom_split_eq box23860_0_gram0_run box23860_0_gram0_left_eq box23860_0_gram0_right_eq box23860_0_gram1_checked box23860_0_gram14_checked

def box23860_0 : CoherenceTree 12 := .box box23860_0_gram0

theorem box23860_0_checked : box23860_0.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (203787883138514, 203972601091980) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 203972601091980)) (t := box23860_0_gram0)
    box23860_0_start_eq box23860_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
