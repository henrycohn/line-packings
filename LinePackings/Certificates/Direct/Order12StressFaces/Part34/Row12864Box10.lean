module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box10.box12864_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box10.box12864_10_gram6

/-! # Gram checks for row 12864 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12864_10_gram0 : Tree 12 := .split 20 0x2130321074a5ba752130321075ba8295ba7540312130321075ba85b743b7ba7563b4b17321303210 4 6 (-116128698489512) box12864_10_gram1 box12864_10_gram6
private theorem box12864_10_gram0_checked : box12864_10_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_start = true :=
  Tree.checkToFrom_split_eq box12864_10_gram0_run box12864_10_gram0_left_eq box12864_10_gram0_right_eq box12864_10_gram1_checked box12864_10_gram6_checked

def box12864_10 : CoherenceTree 12 := .box box12864_10_gram0

theorem box12864_10_checked : box12864_10.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12864_10_gram0)
    box12864_10_start_eq box12864_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
