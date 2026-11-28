module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box12.box30378_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box12.box30378_12_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box12.box30378_12_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box12.box30378_12_gram24

/-! # Gram checks for row 30378 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_12_gram11 : Tree 12 := .split 23 0x63a7a69796baa69796baa697509396baa697908696ba96b798a7a697b497978396ba74ba98a7a697a38797837083 7 11 (48262354558019) box30378_12_gram12 box30378_12_gram23
private theorem box30378_12_gram11_checked : box30378_12_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box30378_12_gram11_run box30378_12_gram11_left_eq box30378_12_gram11_right_eq box30378_12_gram12_checked box30378_12_gram23_checked

def box30378_12_gram10 : Tree 12 := .split 1 0x98b7 7 8 (163152559539059) box30378_12_gram11 box30378_12_gram24
private theorem box30378_12_gram10_checked : box30378_12_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_12_gram10_run box30378_12_gram10_left_eq box30378_12_gram10_right_eq box30378_12_gram11_checked box30378_12_gram24_checked

def box30378_12_gram0 : Tree 12 := .split 16 0x97ba96ba75b9b7a9a9b7b7a9a9b796b7b7a9a9b7a697b7a9a9b7b796b2866082 7 8 (126580222617790) box30378_12_gram1 box30378_12_gram10
private theorem box30378_12_gram0_checked : box30378_12_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_start = true :=
  Tree.checkToFrom_split_eq box30378_12_gram0_run box30378_12_gram0_left_eq box30378_12_gram0_right_eq box30378_12_gram1_checked box30378_12_gram10_checked

def box30378_12 : CoherenceTree 12 := .box box30378_12_gram0

theorem box30378_12_checked : box30378_12.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30378_12_gram0)
    box30378_12_start_eq box30378_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
