module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.box21932_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.box21932_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.box21932_11_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.box21932_11_gram62

/-! # Gram checks for row 21932 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_11_gram17 : Tree 12 := .split 0 0x0 1 2 (85260356554444) box21932_11_gram18 box21932_11_gram43
private theorem box21932_11_gram17_checked : box21932_11_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram17_run box21932_11_gram17_left_eq box21932_11_gram17_right_eq box21932_11_gram18_checked box21932_11_gram43_checked

def box21932_11_gram16 : Tree 12 := .split 0 0x0 2 4 (-66044402335121) box21932_11_gram17 box21932_11_gram62
private theorem box21932_11_gram16_checked : box21932_11_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram16_run box21932_11_gram16_left_eq box21932_11_gram16_right_eq box21932_11_gram17_checked box21932_11_gram62_checked

def box21932_11_gram0 : Tree 12 := .split 4 0x4371735185319460 2 4 (-106592834265143) box21932_11_gram1 box21932_11_gram16
private theorem box21932_11_gram0_checked : box21932_11_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_start = true :=
  Tree.checkToFrom_split_eq box21932_11_gram0_run box21932_11_gram0_left_eq box21932_11_gram0_right_eq box21932_11_gram1_checked box21932_11_gram16_checked

def box21932_11 : CoherenceTree 12 := .box box21932_11_gram0

theorem box21932_11_checked : box21932_11.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21932_11_gram0)
    box21932_11_start_eq box21932_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
