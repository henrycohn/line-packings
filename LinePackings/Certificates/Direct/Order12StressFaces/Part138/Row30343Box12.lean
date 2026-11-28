module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12.box30343_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12.box30343_12_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12.box30343_12_gram26

/-! # Gram checks for row 30343 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_12_gram1 : Tree 12 := .split 0 0x0 1 7 (-136978586289091) box30343_12_gram2 box30343_12_gram11
private theorem box30343_12_gram1_checked : box30343_12_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram1_run box30343_12_gram1_left_eq box30343_12_gram1_right_eq box30343_12_gram2_checked box30343_12_gram11_checked

def box30343_12_gram0 : Tree 12 := .split 9 0x74ba63986497ba86a1b471b4879371937230 1 7 (-85487790461631) box30343_12_gram1 box30343_12_gram26
private theorem box30343_12_gram0_checked : box30343_12_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_start = true :=
  Tree.checkToFrom_split_eq box30343_12_gram0_run box30343_12_gram0_left_eq box30343_12_gram0_right_eq box30343_12_gram1_checked box30343_12_gram26_checked

def box30343_12 : CoherenceTree 12 := .box box30343_12_gram0

theorem box30343_12_checked : box30343_12.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30343_12_gram0)
    box30343_12_start_eq box30343_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
