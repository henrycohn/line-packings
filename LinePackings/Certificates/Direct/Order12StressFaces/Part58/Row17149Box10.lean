module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box10.box17149_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box10.box17149_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box10.box17149_10_gram40

/-! # Gram checks for row 17149 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17149_10_gram1 : Tree 12 := .split 15 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6 5 6 (122307466016991) box17149_10_gram2 box17149_10_gram3
private theorem box17149_10_gram1_checked : box17149_10_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram1_run box17149_10_gram1_left_eq box17149_10_gram1_right_eq box17149_10_gram2_checked box17149_10_gram3_checked

def box17149_10_gram0 : Tree 12 := .split 3 0x764240219460 4 5 (116128698489512) box17149_10_gram1 box17149_10_gram40
private theorem box17149_10_gram0_checked : box17149_10_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_start = true :=
  Tree.checkToFrom_split_eq box17149_10_gram0_run box17149_10_gram0_left_eq box17149_10_gram0_right_eq box17149_10_gram1_checked box17149_10_gram40_checked

def box17149_10 : CoherenceTree 12 := .box box17149_10_gram0

theorem box17149_10_checked : box17149_10.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17149_10_gram0)
    box17149_10_start_eq box17149_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
