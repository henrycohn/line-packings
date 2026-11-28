module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.box12184_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.box12184_8_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.box12184_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.box12184_8_gram44

/-! # Gram checks for row 12184 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_8_gram28 : Tree 12 := .split 0 0x0 0 5 (160892363325204) box12184_8_gram29 box12184_8_gram44
private theorem box12184_8_gram28_checked : box12184_8_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram28_run box12184_8_gram28_left_eq box12184_8_gram28_right_eq box12184_8_gram29_checked box12184_8_gram44_checked

def box12184_8_gram10 : Tree 12 := .split 2 0xa0526052 0 7 (116833522949415) box12184_8_gram11 box12184_8_gram28
private theorem box12184_8_gram10_checked : box12184_8_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram10_run box12184_8_gram10_left_eq box12184_8_gram10_right_eq box12184_8_gram11_checked box12184_8_gram28_checked

def box12184_8_gram0 : Tree 12 := .split 14 0x32102130321021303210213072ba86b953a782b6a2b5b26587a365b2 0 5 (114671920349500) box12184_8_gram1 box12184_8_gram10
private theorem box12184_8_gram0_checked : box12184_8_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_start = true :=
  Tree.checkToFrom_split_eq box12184_8_gram0_run box12184_8_gram0_left_eq box12184_8_gram0_right_eq box12184_8_gram1_checked box12184_8_gram10_checked

def box12184_8 : CoherenceTree 12 := .box box12184_8_gram0

theorem box12184_8_checked : box12184_8.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12184_8_gram0)
    box12184_8_start_eq box12184_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
