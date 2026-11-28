module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10.box27719_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10.box27719_10_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10.box27719_10_gram44

/-! # Gram checks for row 27719 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27719_10_gram8 : Tree 12 := .split 0 0x0 1 6 (118224929257558) box27719_10_gram9 box27719_10_gram44
private theorem box27719_10_gram8_checked : box27719_10_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram8_run box27719_10_gram8_left_eq box27719_10_gram8_right_eq box27719_10_gram9_checked box27719_10_gram44_checked

def box27719_10_gram0 : Tree 12 := .split 4 0xba8663a5a953b041 0 6 (116128698489512) box27719_10_gram1 box27719_10_gram8
private theorem box27719_10_gram0_checked : box27719_10_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_start = true :=
  Tree.checkToFrom_split_eq box27719_10_gram0_run box27719_10_gram0_left_eq box27719_10_gram0_right_eq box27719_10_gram1_checked box27719_10_gram8_checked

def box27719_10 : CoherenceTree 12 := .box box27719_10_gram0

theorem box27719_10_checked : box27719_10.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27719_10_gram0)
    box27719_10_start_eq box27719_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
