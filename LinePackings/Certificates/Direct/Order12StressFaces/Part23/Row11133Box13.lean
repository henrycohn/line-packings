module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box13.box11133_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box13.box11133_13_gram48

/-! # Gram checks for row 11133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11133_13_gram0 : Tree 12 := .split 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b584a995a774a27261 3 6 (112439500217778) box11133_13_gram1 box11133_13_gram48
private theorem box11133_13_gram0_checked : box11133_13_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_start = true :=
  Tree.checkToFrom_split_eq box11133_13_gram0_run box11133_13_gram0_left_eq box11133_13_gram0_right_eq box11133_13_gram1_checked box11133_13_gram48_checked

def box11133_13 : CoherenceTree 12 := .box box11133_13_gram0

theorem box11133_13_checked : box11133_13.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11133_13_gram0)
    box11133_13_start_eq box11133_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
