module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.box30328_2_gram268

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_2_gram1 : Tree 12 := .split 4 0x3120a052b0512150 0 7 (109511385614276) box30328_2_gram2 box30328_2_gram37
private theorem box30328_2_gram1_checked : box30328_2_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram1_run box30328_2_gram1_left_eq box30328_2_gram1_right_eq box30328_2_gram2_checked box30328_2_gram37_checked

def box30328_2_gram97 : Tree 12 := .split 0 0x0 5 7 (-158296614247601) box30328_2_gram98 box30328_2_gram113
private theorem box30328_2_gram97_checked : box30328_2_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram91_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram97_run box30328_2_gram97_left_eq box30328_2_gram97_right_eq box30328_2_gram98_checked box30328_2_gram113_checked

def box30328_2_gram91 : Tree 12 := .split 1 0x2150 0 7 (62096059921958) box30328_2_gram92 box30328_2_gram97
private theorem box30328_2_gram91_checked : box30328_2_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram90_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram91_run box30328_2_gram91_left_eq box30328_2_gram91_right_eq box30328_2_gram92_checked box30328_2_gram97_checked

def box30328_2_gram166 : Tree 12 := .split 0 0x0 0 5 (180634374152753) box30328_2_gram167 box30328_2_gram178
private theorem box30328_2_gram166_checked : box30328_2_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram148_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram166_run box30328_2_gram166_left_eq box30328_2_gram166_right_eq box30328_2_gram167_checked box30328_2_gram178_checked

def box30328_2_gram148 : Tree 12 := .split 1 0xa073 5 7 (-158296614247601) box30328_2_gram149 box30328_2_gram166
private theorem box30328_2_gram148_checked : box30328_2_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram128_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram148_run box30328_2_gram148_left_eq box30328_2_gram148_right_eq box30328_2_gram149_checked box30328_2_gram166_checked

def box30328_2_gram128 : Tree 12 := .split 1 0xa052 0 7 (62096059921958) box30328_2_gram129 box30328_2_gram148
private theorem box30328_2_gram128_checked : box30328_2_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram90_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram128_run box30328_2_gram128_left_eq box30328_2_gram128_right_eq box30328_2_gram129_checked box30328_2_gram148_checked

def box30328_2_gram90 : Tree 12 := .split 0 0x0 0 5 (156926711306594) box30328_2_gram91 box30328_2_gram128
private theorem box30328_2_gram90_checked : box30328_2_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram89_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram90_run box30328_2_gram90_left_eq box30328_2_gram90_right_eq box30328_2_gram91_checked box30328_2_gram128_checked

def box30328_2_gram89 : Tree 12 := .split 0 0x0 5 7 (-112251191496289) box30328_2_gram90 box30328_2_gram193
private theorem box30328_2_gram89_checked : box30328_2_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram88_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram89_run box30328_2_gram89_left_eq box30328_2_gram89_right_eq box30328_2_gram90_checked box30328_2_gram193_checked

def box30328_2_gram207 : Tree 12 := .split 1 0x8073 5 7 (-158296614247601) box30328_2_gram208 box30328_2_gram221
private theorem box30328_2_gram207_checked : box30328_2_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram206_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram207_run box30328_2_gram207_left_eq box30328_2_gram207_right_eq box30328_2_gram208_checked box30328_2_gram221_checked

def box30328_2_gram206 : Tree 12 := .split 0 0x0 0 7 (156926711306594) box30328_2_gram207 box30328_2_gram242
private theorem box30328_2_gram206_checked : box30328_2_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram206_run box30328_2_gram206_left_eq box30328_2_gram206_right_eq box30328_2_gram207_checked box30328_2_gram242_checked

def box30328_2_gram205 : Tree 12 := .split 1 0x72a5 0 5 (156926711306594) box30328_2_gram206 box30328_2_gram251
private theorem box30328_2_gram205_checked : box30328_2_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram204_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram205_run box30328_2_gram205_left_eq box30328_2_gram205_right_eq box30328_2_gram206_checked box30328_2_gram251_checked

def box30328_2_gram204 : Tree 12 := .split 2 0xa0737230 5 7 (-112251191496289) box30328_2_gram205 box30328_2_gram268
private theorem box30328_2_gram204_checked : box30328_2_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram204_run box30328_2_gram204_left_eq box30328_2_gram204_right_eq box30328_2_gram205_checked box30328_2_gram268_checked

def box30328_2_gram88 : Tree 12 := .split 1 0x4051 0 7 (109511385614276) box30328_2_gram89 box30328_2_gram204
private theorem box30328_2_gram88_checked : box30328_2_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram88_run box30328_2_gram88_left_eq box30328_2_gram88_right_eq box30328_2_gram89_checked box30328_2_gram204_checked

def box30328_2_gram0 : Tree 12 := .split 0 0x0 0 5 (109511385614276) box30328_2_gram1 box30328_2_gram88
private theorem box30328_2_gram0_checked : box30328_2_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_start = true :=
  Tree.checkToFrom_split_eq box30328_2_gram0_run box30328_2_gram0_left_eq box30328_2_gram0_right_eq box30328_2_gram1_checked box30328_2_gram88_checked

def box30328_2 : CoherenceTree 12 := .box box30328_2_gram0

theorem box30328_2_checked : box30328_2.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (204157319045446, 204342036998912) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204342036998912)) (t := box30328_2_gram0)
    box30328_2_start_eq box30328_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
