module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.box12184_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.box12184_7_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.box12184_7_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.box12184_7_gram42

/-! # Gram checks for row 12184 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_7_gram26 : Tree 12 := .split 0 0x0 0 5 (160344178163677) box12184_7_gram27 box12184_7_gram42
private theorem box12184_7_gram26_checked : box12184_7_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram26_run box12184_7_gram26_left_eq box12184_7_gram26_right_eq box12184_7_gram27_checked box12184_7_gram42_checked

def box12184_7_gram10 : Tree 12 := .split 3 0xa05260525120 0 7 (116139792878994) box12184_7_gram11 box12184_7_gram26
private theorem box12184_7_gram10_checked : box12184_7_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram10_run box12184_7_gram10_left_eq box12184_7_gram10_right_eq box12184_7_gram11_checked box12184_7_gram26_checked

def box12184_7_gram0 : Tree 12 := .split 12 0x321021303210213072ba86b953a782b6a2b5b26587a365b2 0 5 (113944985933378) box12184_7_gram1 box12184_7_gram10
private theorem box12184_7_gram0_checked : box12184_7_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_start = true :=
  Tree.checkToFrom_split_eq box12184_7_gram0_run box12184_7_gram0_left_eq box12184_7_gram0_right_eq box12184_7_gram1_checked box12184_7_gram10_checked

def box12184_7 : CoherenceTree 12 := .box box12184_7_gram0

theorem box12184_7_checked : box12184_7.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12184_7_gram0)
    box12184_7_start_eq box12184_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
