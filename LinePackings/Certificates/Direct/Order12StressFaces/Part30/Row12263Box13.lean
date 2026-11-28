module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.box12263_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.box12263_13_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.box12263_13_gram86

/-! # Gram checks for row 12263 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12263_13_gram20 : Tree 12 := .split 0 0x0 8 11 (-118321138968951) box12263_13_gram21 box12263_13_gram86
private theorem box12263_13_gram20_checked : box12263_13_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram20_run box12263_13_gram20_left_eq box12263_13_gram20_right_eq box12263_13_gram21_checked box12263_13_gram86_checked

def box12263_13_gram0 : Tree 12 := .split 11 0x213032102130321021303210649792b672b6b976a974 6 8 (-118321138968951) box12263_13_gram1 box12263_13_gram20
private theorem box12263_13_gram0_checked : box12263_13_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_start = true :=
  Tree.checkToFrom_split_eq box12263_13_gram0_run box12263_13_gram0_left_eq box12263_13_gram0_right_eq box12263_13_gram1_checked box12263_13_gram20_checked

def box12263_13 : CoherenceTree 12 := .box box12263_13_gram0

theorem box12263_13_checked : box12263_13.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12263_13_gram0)
    box12263_13_start_eq box12263_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
