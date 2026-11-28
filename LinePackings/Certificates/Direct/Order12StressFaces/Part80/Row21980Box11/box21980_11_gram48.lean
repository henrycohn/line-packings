module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds

/-! # Gram checks for row 21980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram0_right.bind (run row21980Orientation.signs 9 0x215332102153213032102153213063103210))).map Grid.toRows)
private def box21980_11_gram48_run0 : Option (Grid 12) := box21980_11_gram48_run0Rows.map Grid.ofRows
private theorem box21980_11_gram48_run0_eq : (box21980_11_gram0_right.bind (run row21980Orientation.signs 9 0x215332102153213032102153213063103210)) = box21980_11_gram48_run0 := by decide +kernel

private theorem box21980_11_gram48_run : box21980_11_gram0_right.bind (run row21980Orientation.signs 9 0x215332102153213032102153213063103210) = box21980_11_gram48_run0 :=
  box21980_11_gram48_run0_eq

private def box21980_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram48_run0 0 0 1 2 (87413832816476) false).map Grid.toRows)
private def box21980_11_gram48_left : Option (Grid 12) := box21980_11_gram48_leftRows.map Grid.ofRows
private theorem box21980_11_gram48_left_eq : splitChild? row21980Orientation.signs box21980_11_gram48_run0 0 0 1 2 (87413832816476) false = box21980_11_gram48_left := by decide +kernel

private def box21980_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram48_run0 0 0 1 2 (87413832816476) true).map Grid.toRows)
private def box21980_11_gram48_right : Option (Grid 12) := box21980_11_gram48_rightRows.map Grid.ofRows
private theorem box21980_11_gram48_right_eq : splitChild? row21980Orientation.signs box21980_11_gram48_run0 0 0 1 2 (87413832816476) true = box21980_11_gram48_right := by decide +kernel

private def box21980_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram48_left.bind (run row21980Orientation.signs 26 0x63213210218682636382618286328132826186216321827686756132862163218653215365326132825132516341532143213210))).map Grid.toRows)
private def box21980_11_gram49_run0 : Option (Grid 12) := box21980_11_gram49_run0Rows.map Grid.ofRows
private theorem box21980_11_gram49_run0_eq : (box21980_11_gram48_left.bind (run row21980Orientation.signs 26 0x63213210218682636382618286328132826186216321827686756132862163218653215365326132825132516341532143213210)) = box21980_11_gram49_run0 := by decide +kernel

private theorem box21980_11_gram49_run : box21980_11_gram48_left.bind (run row21980Orientation.signs 26 0x63213210218682636382618286328132826186216321827686756132862163218653215365326132825132516341532143213210) = box21980_11_gram49_run0 :=
  box21980_11_gram49_run0_eq

def box21980_11_gram49 : Tree 12 := .close 26 0x63213210218682636382618286328132826186216321827686756132862163218653215365326132825132516341532143213210
private theorem box21980_11_gram49_checked : box21980_11_gram49.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram49_run (by decide +kernel)

private def box21980_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram48_right.bind (run row21980Orientation.signs 14 0x61727132213071203210738582535432703243212130321021303210))).map Grid.toRows)
private def box21980_11_gram50_run0 : Option (Grid 12) := box21980_11_gram50_run0Rows.map Grid.ofRows
private theorem box21980_11_gram50_run0_eq : (box21980_11_gram48_right.bind (run row21980Orientation.signs 14 0x61727132213071203210738582535432703243212130321021303210)) = box21980_11_gram50_run0 := by decide +kernel

private theorem box21980_11_gram50_run : box21980_11_gram48_right.bind (run row21980Orientation.signs 14 0x61727132213071203210738582535432703243212130321021303210) = box21980_11_gram50_run0 :=
  box21980_11_gram50_run0_eq

private def box21980_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram50_run0 0 0 1 6 (-67693066907888) false).map Grid.toRows)
private def box21980_11_gram50_left : Option (Grid 12) := box21980_11_gram50_leftRows.map Grid.ofRows
private theorem box21980_11_gram50_left_eq : splitChild? row21980Orientation.signs box21980_11_gram50_run0 0 0 1 6 (-67693066907888) false = box21980_11_gram50_left := by decide +kernel

private def box21980_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram50_run0 0 0 1 6 (-67693066907888) true).map Grid.toRows)
private def box21980_11_gram50_right : Option (Grid 12) := box21980_11_gram50_rightRows.map Grid.ofRows
private theorem box21980_11_gram50_right_eq : splitChild? row21980Orientation.signs box21980_11_gram50_run0 0 0 1 6 (-67693066907888) true = box21980_11_gram50_right := by decide +kernel

private theorem box21980_11_gram51_run : box21980_11_gram50_left.bind (run row21980Orientation.signs 0 0x0) = box21980_11_gram50_left :=
  run_from_zero row21980Orientation.signs 0 box21980_11_gram50_left

private def box21980_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram50_left 0 0 1 6 (-81231533551609) false).map Grid.toRows)
private def box21980_11_gram51_left : Option (Grid 12) := box21980_11_gram51_leftRows.map Grid.ofRows
private theorem box21980_11_gram51_left_eq : splitChild? row21980Orientation.signs box21980_11_gram50_left 0 0 1 6 (-81231533551609) false = box21980_11_gram51_left := by decide +kernel

private def box21980_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram50_left 0 0 1 6 (-81231533551609) true).map Grid.toRows)
private def box21980_11_gram51_right : Option (Grid 12) := box21980_11_gram51_rightRows.map Grid.ofRows
private theorem box21980_11_gram51_right_eq : splitChild? row21980Orientation.signs box21980_11_gram50_left 0 0 1 6 (-81231533551609) true = box21980_11_gram51_right := by decide +kernel

private def box21980_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram51_left.bind (run row21980Orientation.signs 1 0x6310))).map Grid.toRows)
private def box21980_11_gram52_run0 : Option (Grid 12) := box21980_11_gram52_run0Rows.map Grid.ofRows
private theorem box21980_11_gram52_run0_eq : (box21980_11_gram51_left.bind (run row21980Orientation.signs 1 0x6310)) = box21980_11_gram52_run0 := by decide +kernel

private theorem box21980_11_gram52_run : box21980_11_gram51_left.bind (run row21980Orientation.signs 1 0x6310) = box21980_11_gram52_run0 :=
  box21980_11_gram52_run0_eq

private def box21980_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram52_run0 0 0 1 2 (97394315974148) false).map Grid.toRows)
private def box21980_11_gram52_left : Option (Grid 12) := box21980_11_gram52_leftRows.map Grid.ofRows
private theorem box21980_11_gram52_left_eq : splitChild? row21980Orientation.signs box21980_11_gram52_run0 0 0 1 2 (97394315974148) false = box21980_11_gram52_left := by decide +kernel

private def box21980_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram52_run0 0 0 1 2 (97394315974148) true).map Grid.toRows)
private def box21980_11_gram52_right : Option (Grid 12) := box21980_11_gram52_rightRows.map Grid.ofRows
private theorem box21980_11_gram52_right_eq : splitChild? row21980Orientation.signs box21980_11_gram52_run0 0 0 1 2 (97394315974148) true = box21980_11_gram52_right := by decide +kernel

private def box21980_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram52_left.bind (run row21980Orientation.signs 4 0x3162634163214321))).map Grid.toRows)
private def box21980_11_gram53_run0 : Option (Grid 12) := box21980_11_gram53_run0Rows.map Grid.ofRows
private theorem box21980_11_gram53_run0_eq : (box21980_11_gram52_left.bind (run row21980Orientation.signs 4 0x3162634163214321)) = box21980_11_gram53_run0 := by decide +kernel

private theorem box21980_11_gram53_run : box21980_11_gram52_left.bind (run row21980Orientation.signs 4 0x3162634163214321) = box21980_11_gram53_run0 :=
  box21980_11_gram53_run0_eq

def box21980_11_gram53 : Tree 12 := .close 4 0x3162634163214321
private theorem box21980_11_gram53_checked : box21980_11_gram53.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram53_run (by decide +kernel)

private def box21980_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram52_right.bind (run row21980Orientation.signs 18 0x813271322130712032107385825363727532213074203210738540315321432121303210))).map Grid.toRows)
private def box21980_11_gram54_run0 : Option (Grid 12) := box21980_11_gram54_run0Rows.map Grid.ofRows
private theorem box21980_11_gram54_run0_eq : (box21980_11_gram52_right.bind (run row21980Orientation.signs 18 0x813271322130712032107385825363727532213074203210738540315321432121303210)) = box21980_11_gram54_run0 := by decide +kernel

private theorem box21980_11_gram54_run : box21980_11_gram52_right.bind (run row21980Orientation.signs 18 0x813271322130712032107385825363727532213074203210738540315321432121303210) = box21980_11_gram54_run0 :=
  box21980_11_gram54_run0_eq

private def box21980_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram54_run0 0 0 1 6 (-88000766873470) false).map Grid.toRows)
private def box21980_11_gram54_left : Option (Grid 12) := box21980_11_gram54_leftRows.map Grid.ofRows
private theorem box21980_11_gram54_left_eq : splitChild? row21980Orientation.signs box21980_11_gram54_run0 0 0 1 6 (-88000766873470) false = box21980_11_gram54_left := by decide +kernel

private def box21980_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram54_run0 0 0 1 6 (-88000766873470) true).map Grid.toRows)
private def box21980_11_gram54_right : Option (Grid 12) := box21980_11_gram54_rightRows.map Grid.ofRows
private theorem box21980_11_gram54_right_eq : splitChild? row21980Orientation.signs box21980_11_gram54_run0 0 0 1 6 (-88000766873470) true = box21980_11_gram54_right := by decide +kernel

private def box21980_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram54_left.bind (run row21980Orientation.signs 8 0xb781b821a34242767461436160316310))).map Grid.toRows)
private def box21980_11_gram55_run0 : Option (Grid 12) := box21980_11_gram55_run0Rows.map Grid.ofRows
private theorem box21980_11_gram55_run0_eq : (box21980_11_gram54_left.bind (run row21980Orientation.signs 8 0xb781b821a34242767461436160316310)) = box21980_11_gram55_run0 := by decide +kernel

private theorem box21980_11_gram55_run : box21980_11_gram54_left.bind (run row21980Orientation.signs 8 0xb781b821a34242767461436160316310) = box21980_11_gram55_run0 :=
  box21980_11_gram55_run0_eq

private def box21980_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram55_run0 0 0 1 2 (101044291779887) false).map Grid.toRows)
private def box21980_11_gram55_left : Option (Grid 12) := box21980_11_gram55_leftRows.map Grid.ofRows
private theorem box21980_11_gram55_left_eq : splitChild? row21980Orientation.signs box21980_11_gram55_run0 0 0 1 2 (101044291779887) false = box21980_11_gram55_left := by decide +kernel

private def box21980_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram55_run0 0 0 1 2 (101044291779887) true).map Grid.toRows)
private def box21980_11_gram55_right : Option (Grid 12) := box21980_11_gram55_rightRows.map Grid.ofRows
private theorem box21980_11_gram55_right_eq : splitChild? row21980Orientation.signs box21980_11_gram55_run0 0 0 1 2 (101044291779887) true = box21980_11_gram55_right := by decide +kernel

private def box21980_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram55_left.bind (run row21980Orientation.signs 2 0x10626021))).map Grid.toRows)
private def box21980_11_gram56_run0 : Option (Grid 12) := box21980_11_gram56_run0Rows.map Grid.ofRows
private theorem box21980_11_gram56_run0_eq : (box21980_11_gram55_left.bind (run row21980Orientation.signs 2 0x10626021)) = box21980_11_gram56_run0 := by decide +kernel

private theorem box21980_11_gram56_run : box21980_11_gram55_left.bind (run row21980Orientation.signs 2 0x10626021) = box21980_11_gram56_run0 :=
  box21980_11_gram56_run0_eq

def box21980_11_gram56 : Tree 12 := .close 2 0x10626021
private theorem box21980_11_gram56_checked : box21980_11_gram56.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram56_run (by decide +kernel)

private def box21980_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram55_right.bind (run row21980Orientation.signs 32 0xb096b6a5b065a674b693908398738073986363726072b35265329871867165716371b271b76174617261a751b641b721752173215321702150212130712063103210a187b4a5b1a5916361727162a142a732a132813271328271b25154217321213071203210))).map Grid.toRows)
private def box21980_11_gram57_run0 : Option (Grid 12) := box21980_11_gram57_run0Rows.map Grid.ofRows
private theorem box21980_11_gram57_run0_eq : (box21980_11_gram55_right.bind (run row21980Orientation.signs 32 0xb096b6a5b065a674b693908398738073986363726072b35265329871867165716371b271b76174617261a751b641b721752173215321702150212130712063103210a187b4a5b1a5916361727162a142a732a132813271328271b25154217321213071203210)) = box21980_11_gram57_run0 := by decide +kernel

private def box21980_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram57_run0.bind (run row21980Orientation.signs 19 0xb096b6a5b065a674b693908398738073986363726072b35265329871867165716371b271b761))).map Grid.toRows)
private def box21980_11_gram57_run32 : Option (Grid 12) := box21980_11_gram57_run32Rows.map Grid.ofRows
private theorem box21980_11_gram57_run32_eq : (box21980_11_gram57_run0.bind (run row21980Orientation.signs 19 0xb096b6a5b065a674b693908398738073986363726072b35265329871867165716371b271b761)) = box21980_11_gram57_run32 := by decide +kernel

private theorem box21980_11_gram57_run : box21980_11_gram55_right.bind (run row21980Orientation.signs 51 0xb096b6a5b065a674b693908398738073986363726072b35265329871867165716371b271b76174617261a751b641b721752173215321702150212130712063103210a187b4a5b1a5916361727162a142a732a132813271328271b25154217321213071203210) = box21980_11_gram57_run32 :=
  run_from_eq row21980Orientation.signs 32 19 0xb096b6a5b065a674b693908398738073986363726072b35265329871867165716371b271b76174617261a751b641b721752173215321702150212130712063103210a187b4a5b1a5916361727162a142a732a132813271328271b25154217321213071203210 box21980_11_gram57_run0_eq (box21980_11_gram57_run32_eq)

def box21980_11_gram57 : Tree 12 := .close 51 0xb096b6a5b065a674b693908398738073986363726072b35265329871867165716371b271b76174617261a751b641b721752173215321702150212130712063103210a187b4a5b1a5916361727162a142a732a132813271328271b25154217321213071203210
private theorem box21980_11_gram57_checked : box21980_11_gram57.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram57_run (by decide +kernel)

def box21980_11_gram55 : Tree 12 := .split 8 0xb781b821a34242767461436160316310 1 2 (101044291779887) box21980_11_gram56 box21980_11_gram57
private theorem box21980_11_gram55_checked : box21980_11_gram55.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram55_run box21980_11_gram55_left_eq box21980_11_gram55_right_eq box21980_11_gram56_checked box21980_11_gram57_checked

private def box21980_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram54_right.bind (run row21980Orientation.signs 2 0x32616321))).map Grid.toRows)
private def box21980_11_gram58_run0 : Option (Grid 12) := box21980_11_gram58_run0Rows.map Grid.ofRows
private theorem box21980_11_gram58_run0_eq : (box21980_11_gram54_right.bind (run row21980Orientation.signs 2 0x32616321)) = box21980_11_gram58_run0 := by decide +kernel

private theorem box21980_11_gram58_run : box21980_11_gram54_right.bind (run row21980Orientation.signs 2 0x32616321) = box21980_11_gram58_run0 :=
  box21980_11_gram58_run0_eq

def box21980_11_gram58 : Tree 12 := .close 2 0x32616321
private theorem box21980_11_gram58_checked : box21980_11_gram58.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram58_run (by decide +kernel)

def box21980_11_gram54 : Tree 12 := .split 18 0x813271322130712032107385825363727532213074203210738540315321432121303210 1 6 (-88000766873470) box21980_11_gram55 box21980_11_gram58
private theorem box21980_11_gram54_checked : box21980_11_gram54.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram54_run box21980_11_gram54_left_eq box21980_11_gram54_right_eq box21980_11_gram55_checked box21980_11_gram58_checked

def box21980_11_gram52 : Tree 12 := .split 1 0x6310 1 2 (97394315974148) box21980_11_gram53 box21980_11_gram54
private theorem box21980_11_gram52_checked : box21980_11_gram52.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram52_run box21980_11_gram52_left_eq box21980_11_gram52_right_eq box21980_11_gram53_checked box21980_11_gram54_checked

private def box21980_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram51_right.bind (run row21980Orientation.signs 10 0x2176716461732173736271627432736163216310))).map Grid.toRows)
private def box21980_11_gram59_run0 : Option (Grid 12) := box21980_11_gram59_run0Rows.map Grid.ofRows
private theorem box21980_11_gram59_run0_eq : (box21980_11_gram51_right.bind (run row21980Orientation.signs 10 0x2176716461732173736271627432736163216310)) = box21980_11_gram59_run0 := by decide +kernel

private theorem box21980_11_gram59_run : box21980_11_gram51_right.bind (run row21980Orientation.signs 10 0x2176716461732173736271627432736163216310) = box21980_11_gram59_run0 :=
  box21980_11_gram59_run0_eq

def box21980_11_gram59 : Tree 12 := .close 10 0x2176716461732173736271627432736163216310
private theorem box21980_11_gram59_checked : box21980_11_gram59.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram59_run (by decide +kernel)

def box21980_11_gram51 : Tree 12 := .split 0 0x0 1 6 (-81231533551609) box21980_11_gram52 box21980_11_gram59
private theorem box21980_11_gram51_checked : box21980_11_gram51.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram51_run box21980_11_gram51_left_eq box21980_11_gram51_right_eq box21980_11_gram52_checked box21980_11_gram59_checked

private def box21980_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram50_right.bind (run row21980Orientation.signs 3 0x863186216321))).map Grid.toRows)
private def box21980_11_gram60_run0 : Option (Grid 12) := box21980_11_gram60_run0Rows.map Grid.ofRows
private theorem box21980_11_gram60_run0_eq : (box21980_11_gram50_right.bind (run row21980Orientation.signs 3 0x863186216321)) = box21980_11_gram60_run0 := by decide +kernel

private theorem box21980_11_gram60_run : box21980_11_gram50_right.bind (run row21980Orientation.signs 3 0x863186216321) = box21980_11_gram60_run0 :=
  box21980_11_gram60_run0_eq

def box21980_11_gram60 : Tree 12 := .close 3 0x863186216321
private theorem box21980_11_gram60_checked : box21980_11_gram60.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram60_run (by decide +kernel)

def box21980_11_gram50 : Tree 12 := .split 14 0x61727132213071203210738582535432703243212130321021303210 1 6 (-67693066907888) box21980_11_gram51 box21980_11_gram60
private theorem box21980_11_gram50_checked : box21980_11_gram50.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram50_run box21980_11_gram50_left_eq box21980_11_gram50_right_eq box21980_11_gram51_checked box21980_11_gram60_checked

def box21980_11_gram48 : Tree 12 := .split 9 0x215332102153213032102153213063103210 1 2 (87413832816476) box21980_11_gram49 box21980_11_gram50
theorem box21980_11_gram48_checked : box21980_11_gram48.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram48_run box21980_11_gram48_left_eq box21980_11_gram48_right_eq box21980_11_gram49_checked box21980_11_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
