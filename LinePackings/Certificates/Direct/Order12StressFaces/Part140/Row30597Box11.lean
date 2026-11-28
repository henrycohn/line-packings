module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.box30597_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.box30597_11_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.box30597_11_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.box30597_11_gram58

/-! # Gram checks for row 30597 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_11_gram40 : Tree 12 := .split 1 0x3210 1 10 (174184924591645) box30597_11_gram41 box30597_11_gram58
private theorem box30597_11_gram40_checked : box30597_11_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram40_run box30597_11_gram40_left_eq box30597_11_gram40_right_eq box30597_11_gram41_checked box30597_11_gram58_checked

def box30597_11_gram34 : Tree 12 := .split 1 0x81a5 1 2 (112680231585333) box30597_11_gram35 box30597_11_gram40
private theorem box30597_11_gram34_checked : box30597_11_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram34_run box30597_11_gram34_left_eq box30597_11_gram34_right_eq box30597_11_gram35_checked box30597_11_gram40_checked

def box30597_11_gram0 : Tree 12 := .split 9 0xa675a17521757154a7b2b7a2b06254712160 1 10 (140148735161584) box30597_11_gram1 box30597_11_gram34
private theorem box30597_11_gram0_checked : box30597_11_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_start = true :=
  Tree.checkToFrom_split_eq box30597_11_gram0_run box30597_11_gram0_left_eq box30597_11_gram0_right_eq box30597_11_gram1_checked box30597_11_gram34_checked

def box30597_11 : CoherenceTree 12 := .box box30597_11_gram0

theorem box30597_11_checked : box30597_11.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30597_11_gram0)
    box30597_11_start_eq box30597_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
