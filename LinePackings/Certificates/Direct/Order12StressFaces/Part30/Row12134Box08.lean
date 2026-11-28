module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.box12134_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.box12134_8_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.box12134_8_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.box12134_8_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.box12134_8_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.box12134_8_gram212

/-! # Gram checks for row 12134 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_8_gram43 : Tree 12 := .split 0 0x0 9 10 (114671920349500) box12134_8_gram44 box12134_8_gram79
private theorem box12134_8_gram43_checked : box12134_8_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram43_run box12134_8_gram43_left_eq box12134_8_gram43_right_eq box12134_8_gram44_checked box12134_8_gram79_checked

def box12134_8_gram1 : Tree 12 := .split 0 0x0 3 10 (-114671920349500) box12134_8_gram2 box12134_8_gram43
private theorem box12134_8_gram1_checked : box12134_8_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram1_run box12134_8_gram1_left_eq box12134_8_gram1_right_eq box12134_8_gram2_checked box12134_8_gram43_checked

def box12134_8_gram144 : Tree 12 := .split 0 0x0 9 10 (114671920349500) box12134_8_gram145 box12134_8_gram212
private theorem box12134_8_gram144_checked : box12134_8_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram112_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram144_run box12134_8_gram144_left_eq box12134_8_gram144_right_eq box12134_8_gram145_checked box12134_8_gram212_checked

def box12134_8_gram112 : Tree 12 := .split 1 0x5398 3 10 (-114671920349500) box12134_8_gram113 box12134_8_gram144
private theorem box12134_8_gram112_checked : box12134_8_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram112_run box12134_8_gram112_left_eq box12134_8_gram112_right_eq box12134_8_gram113_checked box12134_8_gram144_checked

def box12134_8_gram0 : Tree 12 := .split 9 0x32102130321021303210213096b592b5b765 3 9 (114671920349500) box12134_8_gram1 box12134_8_gram112
private theorem box12134_8_gram0_checked : box12134_8_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_start = true :=
  Tree.checkToFrom_split_eq box12134_8_gram0_run box12134_8_gram0_left_eq box12134_8_gram0_right_eq box12134_8_gram1_checked box12134_8_gram112_checked

def box12134_8 : CoherenceTree 12 := .box box12134_8_gram0

theorem box12134_8_checked : box12134_8.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12134_8_gram0)
    box12134_8_start_eq box12134_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
