module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.box12134_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.box12134_14_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.box12134_14_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.box12134_14_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.box12134_14_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.box12134_14_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.box12134_14_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.box12134_14_gram244

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_14_gram40 : Tree 12 := .split 1 0xb4a9 3 9 (73916127129659) box12134_14_gram41 box12134_14_gram62
private theorem box12134_14_gram40_checked : box12134_14_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram40_run box12134_14_gram40_left_eq box12134_14_gram40_right_eq box12134_14_gram41_checked box12134_14_gram62_checked

def box12134_14_gram39 : Tree 12 := .split 0 0x0 9 10 (119053892000608) box12134_14_gram40 box12134_14_gram89
private theorem box12134_14_gram39_checked : box12134_14_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram39_run box12134_14_gram39_left_eq box12134_14_gram39_right_eq box12134_14_gram40_checked box12134_14_gram89_checked

def box12134_14_gram1 : Tree 12 := .split 0 0x0 3 10 (-119053892000608) box12134_14_gram2 box12134_14_gram39
private theorem box12134_14_gram1_checked : box12134_14_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram1_run box12134_14_gram1_left_eq box12134_14_gram1_right_eq box12134_14_gram2_checked box12134_14_gram39_checked

def box12134_14_gram153 : Tree 12 := .split 0 0x0 3 9 (164191656871557) box12134_14_gram154 box12134_14_gram191
private theorem box12134_14_gram153_checked : box12134_14_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram152_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram153_run box12134_14_gram153_left_eq box12134_14_gram153_right_eq box12134_14_gram154_checked box12134_14_gram191_checked

def box12134_14_gram152 : Tree 12 := .split 0 0x0 9 10 (119053892000608) box12134_14_gram153 box12134_14_gram244
private theorem box12134_14_gram152_checked : box12134_14_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram122_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram152_run box12134_14_gram152_left_eq box12134_14_gram152_right_eq box12134_14_gram153_checked box12134_14_gram244_checked

def box12134_14_gram122 : Tree 12 := .split 0 0x0 3 10 (-119053892000608) box12134_14_gram123 box12134_14_gram152
private theorem box12134_14_gram122_checked : box12134_14_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram122_run box12134_14_gram122_left_eq box12134_14_gram122_right_eq box12134_14_gram123_checked box12134_14_gram152_checked

def box12134_14_gram0 : Tree 12 := .split 17 0xb89565b22130321095b8b895b26565b240312130321095b896b592b5b76543712130 3 9 (119053892000608) box12134_14_gram1 box12134_14_gram122
private theorem box12134_14_gram0_checked : box12134_14_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_start = true :=
  Tree.checkToFrom_split_eq box12134_14_gram0_run box12134_14_gram0_left_eq box12134_14_gram0_right_eq box12134_14_gram1_checked box12134_14_gram122_checked

def box12134_14 : CoherenceTree 12 := .box box12134_14_gram0

theorem box12134_14_checked : box12134_14.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12134_14_gram0)
    box12134_14_start_eq box12134_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
