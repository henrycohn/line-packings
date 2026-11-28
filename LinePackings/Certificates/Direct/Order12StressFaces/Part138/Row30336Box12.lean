module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12.box30336_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12.box30336_12_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12.box30336_12_gram34

/-! # Gram checks for row 30336 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30336_12_gram6 : Tree 12 := .split 1 0x7194 7 8 (115134239152676) box30336_12_gram7 box30336_12_gram34
private theorem box30336_12_gram6_checked : box30336_12_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_12_gram6_run box30336_12_gram6_left_eq box30336_12_gram6_right_eq box30336_12_gram7_checked box30336_12_gram34_checked

def box30336_12_gram0 : Tree 12 := .split 4 0x53a8a1b482a37263 4 7 (-115134239152676) box30336_12_gram1 box30336_12_gram6
private theorem box30336_12_gram0_checked : box30336_12_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_start = true :=
  Tree.checkToFrom_split_eq box30336_12_gram0_run box30336_12_gram0_left_eq box30336_12_gram0_right_eq box30336_12_gram1_checked box30336_12_gram6_checked

def box30336_12 : CoherenceTree 12 := .box box30336_12_gram0

theorem box30336_12_checked : box30336_12.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30336_12_gram0)
    box30336_12_start_eq box30336_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
