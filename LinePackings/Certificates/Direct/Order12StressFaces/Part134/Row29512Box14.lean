module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.box29512_14_gram218

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_14_gram11 : Tree 12 := .split 0 0x0 0 8 (165176446014548) box29512_14_gram12 box29512_14_gram25
private theorem box29512_14_gram11_checked : box29512_14_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram11_run box29512_14_gram11_left_eq box29512_14_gram11_right_eq box29512_14_gram12_checked box29512_14_gram25_checked

def box29512_14_gram9 : Tree 12 := .split 0 0x0 4 8 (-164191656871557) box29512_14_gram10 box29512_14_gram11
private theorem box29512_14_gram9_checked : box29512_14_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram9_run box29512_14_gram9_left_eq box29512_14_gram9_right_eq box29512_14_gram10_checked box29512_14_gram11_checked

def box29512_14_gram1 : Tree 12 := .split 0 0x0 0 8 (121023470286590) box29512_14_gram2 box29512_14_gram9
private theorem box29512_14_gram1_checked : box29512_14_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram1_run box29512_14_gram1_left_eq box29512_14_gram1_right_eq box29512_14_gram2_checked box29512_14_gram9_checked

def box29512_14_gram149 : Tree 12 := .split 1 0x8320 4 8 (-85200568347397) box29512_14_gram150 box29512_14_gram169
private theorem box29512_14_gram149_checked : box29512_14_gram149.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram133_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram149_run box29512_14_gram149_left_eq box29512_14_gram149_right_eq box29512_14_gram150_checked box29512_14_gram169_checked

def box29512_14_gram133 : Tree 12 := .split 0 0x0 0 8 (187252933878527) box29512_14_gram134 box29512_14_gram149
private theorem box29512_14_gram133_checked : box29512_14_gram133.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram133_run box29512_14_gram133_left_eq box29512_14_gram133_right_eq box29512_14_gram134_checked box29512_14_gram149_checked

def box29512_14_gram75 : Tree 12 := .split 1 0x8340 4 8 (-96485009565134) box29512_14_gram76 box29512_14_gram133
private theorem box29512_14_gram75_checked : box29512_14_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram75_run box29512_14_gram75_left_eq box29512_14_gram75_right_eq box29512_14_gram76_checked box29512_14_gram133_checked

def box29512_14_gram61 : Tree 12 := .split 0 0x0 0 8 (165176446014548) box29512_14_gram62 box29512_14_gram75
private theorem box29512_14_gram61_checked : box29512_14_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram61_run box29512_14_gram61_left_eq box29512_14_gram61_right_eq box29512_14_gram62_checked box29512_14_gram75_checked

def box29512_14_gram192 : Tree 12 := .split 1 0x8320 4 8 (-51347244694185) box29512_14_gram193 box29512_14_gram218
private theorem box29512_14_gram192_checked : box29512_14_gram192.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram186_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram192_run box29512_14_gram192_left_eq box29512_14_gram192_right_eq box29512_14_gram193_checked box29512_14_gram218_checked

def box29512_14_gram186 : Tree 12 := .split 1 0x64a8 0 8 (165176446014548) box29512_14_gram187 box29512_14_gram192
private theorem box29512_14_gram186_checked : box29512_14_gram186.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram186_run box29512_14_gram186_left_eq box29512_14_gram186_right_eq box29512_14_gram187_checked box29512_14_gram192_checked

def box29512_14_gram60 : Tree 12 := .split 0 0x0 4 8 (-73916127129659) box29512_14_gram61 box29512_14_gram186
private theorem box29512_14_gram60_checked : box29512_14_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram60_run box29512_14_gram60_left_eq box29512_14_gram60_right_eq box29512_14_gram61_checked box29512_14_gram186_checked

def box29512_14_gram52 : Tree 12 := .split 0 0x0 0 8 (121023470286590) box29512_14_gram53 box29512_14_gram60
private theorem box29512_14_gram52_checked : box29512_14_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram52_run box29512_14_gram52_left_eq box29512_14_gram52_right_eq box29512_14_gram53_checked box29512_14_gram60_checked

def box29512_14_gram0 : Tree 12 := .split 8 0xba86a986a153a0434270734071407310 4 8 (-119053892000608) box29512_14_gram1 box29512_14_gram52
private theorem box29512_14_gram0_checked : box29512_14_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_start = true :=
  Tree.checkToFrom_split_eq box29512_14_gram0_run box29512_14_gram0_left_eq box29512_14_gram0_right_eq box29512_14_gram1_checked box29512_14_gram52_checked

def box29512_14 : CoherenceTree 12 := .box box29512_14_gram0

theorem box29512_14_checked : box29512_14.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29512_14_gram0)
    box29512_14_start_eq box29512_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
