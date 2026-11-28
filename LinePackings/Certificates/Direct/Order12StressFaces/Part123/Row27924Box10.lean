module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.box27924_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.box27924_10_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.box27924_10_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.box27924_10_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.box27924_10_gram58

/-! # Gram checks for row 27924 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_10_gram16 : Tree 12 := .split 1 0x8271 3 7 (62315717374693) box27924_10_gram17 box27924_10_gram38
private theorem box27924_10_gram16_checked : box27924_10_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram16_run box27924_10_gram16_left_eq box27924_10_gram16_right_eq box27924_10_gram17_checked box27924_10_gram38_checked

def box27924_10_gram15 : Tree 12 := .split 0 0x0 1 7 (-68785721636039) box27924_10_gram16 box27924_10_gram57
private theorem box27924_10_gram15_checked : box27924_10_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram15_run box27924_10_gram15_left_eq box27924_10_gram15_right_eq box27924_10_gram16_checked box27924_10_gram57_checked

def box27924_10_gram14 : Tree 12 := .split 0 0x0 3 7 (100225715885136) box27924_10_gram15 box27924_10_gram58
private theorem box27924_10_gram14_checked : box27924_10_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram14_run box27924_10_gram14_left_eq box27924_10_gram14_right_eq box27924_10_gram15_checked box27924_10_gram58_checked

def box27924_10_gram0 : Tree 12 := .split 6 0x32107398a784a184b0932150 1 7 (-113165724407828) box27924_10_gram1 box27924_10_gram14
private theorem box27924_10_gram0_checked : box27924_10_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_start = true :=
  Tree.checkToFrom_split_eq box27924_10_gram0_run box27924_10_gram0_left_eq box27924_10_gram0_right_eq box27924_10_gram1_checked box27924_10_gram14_checked

def box27924_10 : CoherenceTree 12 := .box box27924_10_gram0

theorem box27924_10_checked : box27924_10.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27924_10_gram0)
    box27924_10_start_eq box27924_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
