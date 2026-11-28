module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box08.box23973_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box08.box23973_8_gram4

/-! # Gram checks for row 23973 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23973_8_gram0 : Tree 12 := .split 26 0x324042534051432150212130324040514321502121304253432132402130321042534321213032104251b0418531214021303210 0 7 (156836050794066) box23973_8_gram1 box23973_8_gram4
private theorem box23973_8_gram0_checked : box23973_8_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_8_start = true :=
  Tree.checkToFrom_split_eq box23973_8_gram0_run box23973_8_gram0_left_eq box23973_8_gram0_right_eq box23973_8_gram1_checked box23973_8_gram4_checked

def box23973_8 : CoherenceTree 12 := .box box23973_8_gram0

theorem box23973_8_checked : box23973_8.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23973_8_gram0)
    box23973_8_start_eq box23973_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
