module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram165
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.box18909_1_gram184

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_1_gram20 : Tree 12 := .split 2 0x61949051 5 9 (-5055006819447) box18909_1_gram21 box18909_1_gram32
private theorem box18909_1_gram20_checked : box18909_1_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram20_run box18909_1_gram20_left_eq box18909_1_gram20_right_eq box18909_1_gram21_checked box18909_1_gram32_checked

def box18909_1_gram19 : Tree 12 := .split 0 0x0 1 9 (78905891613438) box18909_1_gram20 box18909_1_gram57
private theorem box18909_1_gram19_checked : box18909_1_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram19_run box18909_1_gram19_left_eq box18909_1_gram19_right_eq box18909_1_gram20_checked box18909_1_gram57_checked

def box18909_1_gram1 : Tree 12 := .split 20 0x21303210215342103210213032102153605250212130321072532153213032102153935121303210 3 9 (-95798907803393) box18909_1_gram2 box18909_1_gram19
private theorem box18909_1_gram1_checked : box18909_1_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram1_run box18909_1_gram1_left_eq box18909_1_gram1_right_eq box18909_1_gram2_checked box18909_1_gram19_checked

def box18909_1_gram91 : Tree 12 := .split 0 0x0 1 9 (78905891613438) box18909_1_gram92 box18909_1_gram117
private theorem box18909_1_gram91_checked : box18909_1_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram90_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram91_run box18909_1_gram91_left_eq box18909_1_gram91_right_eq box18909_1_gram92_checked box18909_1_gram117_checked

def box18909_1_gram168 : Tree 12 := .split 1 0x9174 3 9 (-62142239410325) box18909_1_gram169 box18909_1_gram184
private theorem box18909_1_gram168_checked : box18909_1_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram164_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram168_run box18909_1_gram168_left_eq box18909_1_gram168_right_eq box18909_1_gram169_checked box18909_1_gram184_checked

def box18909_1_gram164 : Tree 12 := .split 0 0x0 1 9 (78905891613438) box18909_1_gram165 box18909_1_gram168
private theorem box18909_1_gram164_checked : box18909_1_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram90_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram164_run box18909_1_gram164_left_eq box18909_1_gram164_right_eq box18909_1_gram165_checked box18909_1_gram168_checked

def box18909_1_gram90 : Tree 12 := .split 0 0x0 5 9 (126506814609015) box18909_1_gram91 box18909_1_gram164
private theorem box18909_1_gram90_checked : box18909_1_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram66_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram90_run box18909_1_gram90_left_eq box18909_1_gram90_right_eq box18909_1_gram91_checked box18909_1_gram164_checked

def box18909_1_gram66 : Tree 12 := .split 14 0x60525021213032102153213032102153213032102153213032102153 3 9 (-109603744591010) box18909_1_gram67 box18909_1_gram90
private theorem box18909_1_gram66_checked : box18909_1_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram66_run box18909_1_gram66_left_eq box18909_1_gram66_right_eq box18909_1_gram67_checked box18909_1_gram90_checked

def box18909_1_gram0 : Tree 12 := .split 12 0x21303210215321303210a1752153a9719531438021303210 5 9 (48486874265651) box18909_1_gram1 box18909_1_gram66
private theorem box18909_1_gram0_checked : box18909_1_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_start = true :=
  Tree.checkToFrom_split_eq box18909_1_gram0_run box18909_1_gram0_left_eq box18909_1_gram0_right_eq box18909_1_gram1_checked box18909_1_gram66_checked

def box18909_1 : CoherenceTree 12 := .box box18909_1_gram0

theorem box18909_1_checked : box18909_1.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18909_1_gram0)
    box18909_1_start_eq box18909_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
