module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.box29512_15_gram244

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_15_gram11 : Tree 12 := .split 0 0x0 0 8 (165712614131302) box29512_15_gram12 box29512_15_gram25
private theorem box29512_15_gram11_checked : box29512_15_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram11_run box29512_15_gram11_left_eq box29512_15_gram11_right_eq box29512_15_gram12_checked box29512_15_gram25_checked

def box29512_15_gram9 : Tree 12 := .split 0 0x0 4 8 (-164743236225480) box29512_15_gram10 box29512_15_gram11
private theorem box29512_15_gram9_checked : box29512_15_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram9_run box29512_15_gram9_left_eq box29512_15_gram9_right_eq box29512_15_gram10_checked box29512_15_gram11_checked

def box29512_15_gram1 : Tree 12 := .split 0 0x0 0 8 (121726370613165) box29512_15_gram2 box29512_15_gram9
private theorem box29512_15_gram1_checked : box29512_15_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram1_run box29512_15_gram1_left_eq box29512_15_gram1_right_eq box29512_15_gram2_checked box29512_15_gram9_checked

def box29512_15_gram76 : Tree 12 := .split 0 0x0 0 8 (187705735890370) box29512_15_gram77 box29512_15_gram108
private theorem box29512_15_gram76_checked : box29512_15_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram76_run box29512_15_gram76_left_eq box29512_15_gram76_right_eq box29512_15_gram77_checked box29512_15_gram108_checked

def box29512_15_gram161 : Tree 12 := .split 1 0x8320 4 8 (-86070898733552) box29512_15_gram162 box29512_15_gram185
private theorem box29512_15_gram161_checked : box29512_15_gram161.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram161_run box29512_15_gram161_left_eq box29512_15_gram161_right_eq box29512_15_gram162_checked box29512_15_gram185_checked

def box29512_15_gram141 : Tree 12 := .split 0 0x0 0 8 (187705735890370) box29512_15_gram142 box29512_15_gram161
private theorem box29512_15_gram141_checked : box29512_15_gram141.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram141_run box29512_15_gram141_left_eq box29512_15_gram141_right_eq box29512_15_gram142_checked box29512_15_gram161_checked

def box29512_15_gram75 : Tree 12 := .split 1 0x8340 4 8 (-97309804089542) box29512_15_gram76 box29512_15_gram141
private theorem box29512_15_gram75_checked : box29512_15_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram75_run box29512_15_gram75_left_eq box29512_15_gram75_right_eq box29512_15_gram76_checked box29512_15_gram141_checked

def box29512_15_gram59 : Tree 12 := .split 0 0x0 0 8 (165712614131302) box29512_15_gram60 box29512_15_gram75
private theorem box29512_15_gram59_checked : box29512_15_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram59_run box29512_15_gram59_left_eq box29512_15_gram59_right_eq box29512_15_gram60_checked box29512_15_gram75_checked

def box29512_15_gram211 : Tree 12 := .split 0 0x0 0 8 (187705735890370) box29512_15_gram212 box29512_15_gram219
private theorem box29512_15_gram211_checked : box29512_15_gram211.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram210_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram211_run box29512_15_gram211_left_eq box29512_15_gram211_right_eq box29512_15_gram212_checked box29512_15_gram219_checked

def box29512_15_gram210 : Tree 12 := .split 1 0x8320 4 8 (-52354182665582) box29512_15_gram211 box29512_15_gram244
private theorem box29512_15_gram210_checked : box29512_15_gram210.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram204_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram210_run box29512_15_gram210_left_eq box29512_15_gram210_right_eq box29512_15_gram211_checked box29512_15_gram244_checked

def box29512_15_gram204 : Tree 12 := .split 1 0x64a8 0 8 (165712614131302) box29512_15_gram205 box29512_15_gram210
private theorem box29512_15_gram204_checked : box29512_15_gram204.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram204_run box29512_15_gram204_left_eq box29512_15_gram204_right_eq box29512_15_gram205_checked box29512_15_gram210_checked

def box29512_15_gram58 : Tree 12 := .split 0 0x0 4 8 (-74831993377562) box29512_15_gram59 box29512_15_gram204
private theorem box29512_15_gram58_checked : box29512_15_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram58_run box29512_15_gram58_left_eq box29512_15_gram58_right_eq box29512_15_gram59_checked box29512_15_gram204_checked

def box29512_15_gram50 : Tree 12 := .split 0 0x0 0 8 (121726370613165) box29512_15_gram51 box29512_15_gram58
private theorem box29512_15_gram50_checked : box29512_15_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram50_run box29512_15_gram50_left_eq box29512_15_gram50_right_eq box29512_15_gram51_checked box29512_15_gram58_checked

def box29512_15_gram0 : Tree 12 := .split 8 0xa98654a3a153a0434270734071407310 4 8 (-119787614801521) box29512_15_gram1 box29512_15_gram50
private theorem box29512_15_gram0_checked : box29512_15_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_start = true :=
  Tree.checkToFrom_split_eq box29512_15_gram0_run box29512_15_gram0_left_eq box29512_15_gram0_right_eq box29512_15_gram1_checked box29512_15_gram50_checked

def box29512_15 : CoherenceTree 12 := .box box29512_15_gram0

theorem box29512_15_checked : box29512_15.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box29512_15_gram0)
    box29512_15_start_eq box29512_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
