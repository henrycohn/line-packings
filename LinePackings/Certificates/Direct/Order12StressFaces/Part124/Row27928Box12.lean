module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.box27928_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.box27928_12_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.box27928_12_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.box27928_12_gram56

/-! # Gram checks for row 27928 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_12_gram2 : Tree 12 := .split 0 0x0 1 9 (73201915044437) box27928_12_gram3 box27928_12_gram22
private theorem box27928_12_gram2_checked : box27928_12_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram2_run box27928_12_gram2_left_eq box27928_12_gram2_right_eq box27928_12_gram3_checked box27928_12_gram22_checked

def box27928_12_gram1 : Tree 12 := .split 2 0x82308091 1 6 (95956707496755) box27928_12_gram2 box27928_12_gram43
private theorem box27928_12_gram1_checked : box27928_12_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram1_run box27928_12_gram1_left_eq box27928_12_gram1_right_eq box27928_12_gram2_checked box27928_12_gram43_checked

def box27928_12_gram0 : Tree 12 := .split 7 0x213032102130321021305263b653 1 9 (115751212583107) box27928_12_gram1 box27928_12_gram56
private theorem box27928_12_gram0_checked : box27928_12_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_start = true :=
  Tree.checkToFrom_split_eq box27928_12_gram0_run box27928_12_gram0_left_eq box27928_12_gram0_right_eq box27928_12_gram1_checked box27928_12_gram56_checked

def box27928_12 : CoherenceTree 12 := .box box27928_12_gram0

theorem box27928_12_checked : box27928_12.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27928_12_gram0)
    box27928_12_start_eq box27928_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
