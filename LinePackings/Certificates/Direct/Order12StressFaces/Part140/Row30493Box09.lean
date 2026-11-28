module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram147
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram174
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.box30493_9_gram194

/-! # Gram checks for row 30493 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_9_gram19 : Tree 12 := .split 3 0xb36131202153 2 3 (82993018307407) box30493_9_gram20 box30493_9_gram47
private theorem box30493_9_gram19_checked : box30493_9_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram19_run box30493_9_gram19_left_eq box30493_9_gram19_right_eq box30493_9_gram20_checked box30493_9_gram47_checked

def box30493_9_gram88 : Tree 12 := .split 2 0x87207032 3 5 (-80868917907517) box30493_9_gram89 box30493_9_gram104
private theorem box30493_9_gram88_checked : box30493_9_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram68_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram88_run box30493_9_gram88_left_eq box30493_9_gram88_right_eq box30493_9_gram89_checked box30493_9_gram104_checked

def box30493_9_gram68 : Tree 12 := .split 0 0x0 2 3 (82993018307407) box30493_9_gram69 box30493_9_gram88
private theorem box30493_9_gram68_checked : box30493_9_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram68_run box30493_9_gram68_left_eq box30493_9_gram68_right_eq box30493_9_gram69_checked box30493_9_gram88_checked

def box30493_9_gram18 : Tree 12 := .split 0 0x0 3 5 (-92379220116637) box30493_9_gram19 box30493_9_gram68
private theorem box30493_9_gram18_checked : box30493_9_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram18_run box30493_9_gram18_left_eq box30493_9_gram18_right_eq box30493_9_gram19_checked box30493_9_gram68_checked

def box30493_9_gram16 : Tree 12 := .split 0 0x0 2 3 (63101147825576) box30493_9_gram17 box30493_9_gram18
private theorem box30493_9_gram16_checked : box30493_9_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram16_run box30493_9_gram16_left_eq box30493_9_gram16_right_eq box30493_9_gram17_checked box30493_9_gram18_checked

def box30493_9_gram128 : Tree 12 := .split 1 0x7032 3 5 (-57848313489276) box30493_9_gram129 box30493_9_gram140
private theorem box30493_9_gram128_checked : box30493_9_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram118_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram128_run box30493_9_gram128_left_eq box30493_9_gram128_right_eq box30493_9_gram129_checked box30493_9_gram140_checked

def box30493_9_gram118 : Tree 12 := .split 0 0x0 2 3 (82993018307407) box30493_9_gram119 box30493_9_gram128
private theorem box30493_9_gram118_checked : box30493_9_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram117_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram118_run box30493_9_gram118_left_eq box30493_9_gram118_right_eq box30493_9_gram119_checked box30493_9_gram128_checked

def box30493_9_gram117 : Tree 12 := .split 1 0x7032 3 5 (-46338011280155) box30493_9_gram118 box30493_9_gram147
private theorem box30493_9_gram117_checked : box30493_9_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram115_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram117_run box30493_9_gram117_left_eq box30493_9_gram117_right_eq box30493_9_gram118_checked box30493_9_gram147_checked

def box30493_9_gram115 : Tree 12 := .split 0 0x0 2 3 (63101147825576) box30493_9_gram116 box30493_9_gram117
private theorem box30493_9_gram115_checked : box30493_9_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram115_run box30493_9_gram115_left_eq box30493_9_gram115_right_eq box30493_9_gram116_checked box30493_9_gram117_checked

def box30493_9_gram15 : Tree 12 := .split 0 0x0 3 5 (-69358615698396) box30493_9_gram16 box30493_9_gram115
private theorem box30493_9_gram15_checked : box30493_9_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram15_run box30493_9_gram15_left_eq box30493_9_gram15_right_eq box30493_9_gram16_checked box30493_9_gram115_checked

def box30493_9_gram173 : Tree 12 := .split 1 0x7032 3 5 (-46338011280155) box30493_9_gram174 box30493_9_gram185
private theorem box30493_9_gram173_checked : box30493_9_gram173.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram172_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram173_run box30493_9_gram173_left_eq box30493_9_gram173_right_eq box30493_9_gram174_checked box30493_9_gram185_checked

def box30493_9_gram172 : Tree 12 := .split 2 0xb3753265 2 3 (135396203095531) box30493_9_gram173 box30493_9_gram194
private theorem box30493_9_gram172_checked : box30493_9_gram172.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram154_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram172_run box30493_9_gram172_left_eq box30493_9_gram172_right_eq box30493_9_gram173_checked box30493_9_gram194_checked

def box30493_9_gram154 : Tree 12 := .split 3 0x215398322130 3 5 (-69358615698396) box30493_9_gram155 box30493_9_gram172
private theorem box30493_9_gram154_checked : box30493_9_gram154.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram154_run box30493_9_gram154_left_eq box30493_9_gram154_right_eq box30493_9_gram155_checked box30493_9_gram172_checked

def box30493_9_gram14 : Tree 12 := .split 0 0x0 2 3 (102884888789238) box30493_9_gram15 box30493_9_gram154
private theorem box30493_9_gram14_checked : box30493_9_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram14_run box30493_9_gram14_left_eq box30493_9_gram14_right_eq box30493_9_gram15_checked box30493_9_gram154_checked

def box30493_9_gram0 : Tree 12 := .split 2 0xb1655061 3 5 (-115399824534878) box30493_9_gram1 box30493_9_gram14
private theorem box30493_9_gram0_checked : box30493_9_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_start = true :=
  Tree.checkToFrom_split_eq box30493_9_gram0_run box30493_9_gram0_left_eq box30493_9_gram0_right_eq box30493_9_gram1_checked box30493_9_gram14_checked

def box30493_9 : CoherenceTree 12 := .box box30493_9_gram0

theorem box30493_9_checked : box30493_9.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30493_9_gram0)
    box30493_9_start_eq box30493_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
