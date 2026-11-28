module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box10.box22006_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box10.box22006_10_gram2

/-! # Gram checks for row 22006 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22006_10_gram0 : Tree 12 := .split 17 0x80515021213032102153b7623210a3977385b285718561852153a642658121303210 7 11 (-115628117891555) box22006_10_gram1 box22006_10_gram2
private theorem box22006_10_gram0_checked : box22006_10_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_10_start = true :=
  Tree.checkToFrom_split_eq box22006_10_gram0_run box22006_10_gram0_left_eq box22006_10_gram0_right_eq box22006_10_gram1_checked box22006_10_gram2_checked

def box22006_10 : CoherenceTree 12 := .box box22006_10_gram0

theorem box22006_10_checked : box22006_10.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22006_10_gram0)
    box22006_10_start_eq box22006_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
