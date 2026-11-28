module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram192
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram223
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram243
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram275
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.box19941_17_gram310

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_17_gram12 : Tree 12 := .split 5 0x7083817393b887b381b3 1 11 (45816331701842) box19941_17_gram13 box19941_17_gram26
private theorem box19941_17_gram12_checked : box19941_17_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram12_run box19941_17_gram12_left_eq box19941_17_gram12_right_eq box19941_17_gram13_checked box19941_17_gram26_checked

def box19941_17_gram47 : Tree 12 := .split 0 0x0 1 11 (45816331701842) box19941_17_gram48 box19941_17_gram67
private theorem box19941_17_gram47_checked : box19941_17_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram47_run box19941_17_gram47_left_eq box19941_17_gram47_right_eq box19941_17_gram48_checked box19941_17_gram67_checked

def box19941_17_gram11 : Tree 12 := .split 0 0x0 3 11 (-137985745758452) box19941_17_gram12 box19941_17_gram47
private theorem box19941_17_gram11_checked : box19941_17_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram11_run box19941_17_gram11_left_eq box19941_17_gram11_right_eq box19941_17_gram12_checked box19941_17_gram47_checked

def box19941_17_gram10 : Tree 12 := .split 0 0x0 4 11 (68858685215994) box19941_17_gram11 box19941_17_gram92
private theorem box19941_17_gram10_checked : box19941_17_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram10_run box19941_17_gram10_left_eq box19941_17_gram10_right_eq box19941_17_gram11_checked box19941_17_gram92_checked

def box19941_17_gram4 : Tree 12 := .split 1 0xb731 3 11 (-161028099272604) box19941_17_gram5 box19941_17_gram10
private theorem box19941_17_gram4_checked : box19941_17_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram4_run box19941_17_gram4_left_eq box19941_17_gram4_right_eq box19941_17_gram5_checked box19941_17_gram10_checked

def box19941_17_gram114 : Tree 12 := .split 0 0x0 1 11 (91901038730146) box19941_17_gram115 box19941_17_gram138
private theorem box19941_17_gram114_checked : box19941_17_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram114_run box19941_17_gram114_left_eq box19941_17_gram114_right_eq box19941_17_gram115_checked box19941_17_gram138_checked

def box19941_17_gram113 : Tree 12 := .split 1 0xb731 4 11 (68858685215994) box19941_17_gram114 box19941_17_gram139
private theorem box19941_17_gram113_checked : box19941_17_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram113_run box19941_17_gram113_left_eq box19941_17_gram113_right_eq box19941_17_gram114_checked box19941_17_gram139_checked

def box19941_17_gram3 : Tree 12 := .split 0 0x0 1 11 (68858685215994) box19941_17_gram4 box19941_17_gram113
private theorem box19941_17_gram3_checked : box19941_17_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram3_run box19941_17_gram3_left_eq box19941_17_gram3_right_eq box19941_17_gram4_checked box19941_17_gram113_checked

def box19941_17_gram2 : Tree 12 := .split 1 0x93b8 4 11 (114943392244299) box19941_17_gram3 box19941_17_gram144
private theorem box19941_17_gram2_checked : box19941_17_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram2_run box19941_17_gram2_left_eq box19941_17_gram2_right_eq box19941_17_gram3_checked box19941_17_gram144_checked

def box19941_17_gram191 : Tree 12 := .split 0 0x0 4 11 (68858685215994) box19941_17_gram192 box19941_17_gram223
private theorem box19941_17_gram191_checked : box19941_17_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram190_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram191_run box19941_17_gram191_left_eq box19941_17_gram191_right_eq box19941_17_gram192_checked box19941_17_gram223_checked

def box19941_17_gram190 : Tree 12 := .split 0 0x0 3 11 (-68858685215995) box19941_17_gram191 box19941_17_gram242
private theorem box19941_17_gram190_checked : box19941_17_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram162_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram190_run box19941_17_gram190_left_eq box19941_17_gram190_right_eq box19941_17_gram191_checked box19941_17_gram242_checked

def box19941_17_gram162 : Tree 12 := .split 0 0x0 1 11 (68858685215994) box19941_17_gram163 box19941_17_gram190
private theorem box19941_17_gram162_checked : box19941_17_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram162_run box19941_17_gram162_left_eq box19941_17_gram162_right_eq box19941_17_gram163_checked box19941_17_gram190_checked

def box19941_17_gram161 : Tree 12 := .split 1 0xb083 4 11 (114943392244299) box19941_17_gram162 box19941_17_gram243
private theorem box19941_17_gram161_checked : box19941_17_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram161_run box19941_17_gram161_left_eq box19941_17_gram161_right_eq box19941_17_gram162_checked box19941_17_gram243_checked

def box19941_17_gram1 : Tree 12 := .split 22 0x6571615360525021823021306320612042103210725321533210215360526032502121303210215321303210 3 11 (-114943392244299) box19941_17_gram2 box19941_17_gram161
private theorem box19941_17_gram1_checked : box19941_17_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram1_run box19941_17_gram1_left_eq box19941_17_gram1_right_eq box19941_17_gram2_checked box19941_17_gram161_checked

def box19941_17_gram274 : Tree 12 := .split 25 0x657161204210605275326032502121303210725361532153213032102153213032102153213032102153b351b25121303210 4 11 (114943392244299) box19941_17_gram275 box19941_17_gram310
private theorem box19941_17_gram274_checked : box19941_17_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram274_run box19941_17_gram274_left_eq box19941_17_gram274_right_eq box19941_17_gram275_checked box19941_17_gram310_checked

def box19941_17_gram0 : Tree 12 := .split 18 0x213032102153321021532130321021532130321021532130321021533251753121303210 1 11 (114943392244299) box19941_17_gram1 box19941_17_gram274
private theorem box19941_17_gram0_checked : box19941_17_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_start = true :=
  Tree.checkToFrom_split_eq box19941_17_gram0_run box19941_17_gram0_left_eq box19941_17_gram0_right_eq box19941_17_gram1_checked box19941_17_gram274_checked

def box19941_17 : CoherenceTree 12 := .box box19941_17_gram0

theorem box19941_17_checked : box19941_17.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (206928088347442, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (206928088347442, 207112806300908)) (t := box19941_17_gram0)
    box19941_17_start_eq box19941_17_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
