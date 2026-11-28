module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram192
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram223
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram228
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram237
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram244
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.box30493_13_gram262

/-! # Gram checks for row 30493 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_13_gram15 : Tree 12 := .split 5 0xb360b075715321535032 2 3 (74245949029089) box30493_13_gram16 box30493_13_gram23
private theorem box30493_13_gram15_checked : box30493_13_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram15_run box30493_13_gram15_left_eq box30493_13_gram15_right_eq box30493_13_gram16_checked box30493_13_gram23_checked

def box30493_13_gram14 : Tree 12 := .split 1 0x7032 3 5 (-106991283110624) box30493_13_gram15 box30493_13_gram36
private theorem box30493_13_gram14_checked : box30493_13_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram14_run box30493_13_gram14_left_eq box30493_13_gram14_right_eq box30493_13_gram15_checked box30493_13_gram36_checked

def box30493_13_gram59 : Tree 12 := .split 2 0x21537032 3 5 (-106991283110624) box30493_13_gram60 box30493_13_gram67
private theorem box30493_13_gram59_checked : box30493_13_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram59_run box30493_13_gram59_left_eq box30493_13_gram59_right_eq box30493_13_gram60_checked box30493_13_gram67_checked

def box30493_13_gram13 : Tree 12 := .split 0 0x0 2 3 (83558680414441) box30493_13_gram14 box30493_13_gram59
private theorem box30493_13_gram13_checked : box30493_13_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram13_run box30493_13_gram13_left_eq box30493_13_gram13_right_eq box30493_13_gram14_checked box30493_13_gram59_checked

def box30493_13_gram83 : Tree 12 := .split 2 0x87207032 3 5 (-84331571393968) box30493_13_gram84 box30493_13_gram99
private theorem box30493_13_gram83_checked : box30493_13_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram83_run box30493_13_gram83_left_eq box30493_13_gram83_right_eq box30493_13_gram84_checked box30493_13_gram99_checked

def box30493_13_gram111 : Tree 12 := .split 0 0x0 2 3 (92871411799793) box30493_13_gram112 box30493_13_gram125
private theorem box30493_13_gram111_checked : box30493_13_gram111.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram111_run box30493_13_gram111_left_eq box30493_13_gram111_right_eq box30493_13_gram112_checked box30493_13_gram125_checked

def box30493_13_gram132 : Tree 12 := .split 2 0x87208253 2 3 (92871411799793) box30493_13_gram133 box30493_13_gram140
private theorem box30493_13_gram132_checked : box30493_13_gram132.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram132_run box30493_13_gram132_left_eq box30493_13_gram132_right_eq box30493_13_gram133_checked box30493_13_gram140_checked

def box30493_13_gram110 : Tree 12 := .split 2 0x95327032 3 5 (-84331571393968) box30493_13_gram111 box30493_13_gram132
private theorem box30493_13_gram110_checked : box30493_13_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram110_run box30493_13_gram110_left_eq box30493_13_gram110_right_eq box30493_13_gram111_checked box30493_13_gram132_checked

def box30493_13_gram82 : Tree 12 := .split 0 0x0 2 3 (83558680414441) box30493_13_gram83 box30493_13_gram110
private theorem box30493_13_gram82_checked : box30493_13_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram82_run box30493_13_gram82_left_eq box30493_13_gram82_right_eq box30493_13_gram83_checked box30493_13_gram110_checked

def box30493_13_gram12 : Tree 12 := .split 0 0x0 3 5 (-95661427252296) box30493_13_gram13 box30493_13_gram82
private theorem box30493_13_gram12_checked : box30493_13_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram12_run box30493_13_gram12_left_eq box30493_13_gram12_right_eq box30493_13_gram13_checked box30493_13_gram82_checked

def box30493_13_gram10 : Tree 12 := .split 0 0x0 2 3 (64933217643737) box30493_13_gram11 box30493_13_gram12
private theorem box30493_13_gram10_checked : box30493_13_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram10_run box30493_13_gram10_left_eq box30493_13_gram10_right_eq box30493_13_gram11_checked box30493_13_gram12_checked

def box30493_13_gram151 : Tree 12 := .split 1 0x5073 3 5 (-61671859677312) box30493_13_gram152 box30493_13_gram163
private theorem box30493_13_gram151_checked : box30493_13_gram151.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram150_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram151_run box30493_13_gram151_left_eq box30493_13_gram151_right_eq box30493_13_gram152_checked box30493_13_gram163_checked

def box30493_13_gram169 : Tree 12 := .split 2 0x87208253 2 3 (92871411799793) box30493_13_gram170 box30493_13_gram177
private theorem box30493_13_gram169_checked : box30493_13_gram169.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram168_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram169_run box30493_13_gram169_left_eq box30493_13_gram169_right_eq box30493_13_gram170_checked box30493_13_gram177_checked

def box30493_13_gram168 : Tree 12 := .split 0 0x0 3 5 (-61671859677312) box30493_13_gram169 box30493_13_gram184
private theorem box30493_13_gram168_checked : box30493_13_gram168.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram150_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram168_run box30493_13_gram168_left_eq box30493_13_gram168_right_eq box30493_13_gram169_checked box30493_13_gram184_checked

def box30493_13_gram150 : Tree 12 := .split 0 0x0 2 3 (83558680414441) box30493_13_gram151 box30493_13_gram168
private theorem box30493_13_gram150_checked : box30493_13_gram150.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram149_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram150_run box30493_13_gram150_left_eq box30493_13_gram150_right_eq box30493_13_gram151_checked box30493_13_gram168_checked

def box30493_13_gram191 : Tree 12 := .split 3 0x63b5b3755073 2 3 (83558680414441) box30493_13_gram192 box30493_13_gram195
private theorem box30493_13_gram191_checked : box30493_13_gram191.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram149_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram191_run box30493_13_gram191_left_eq box30493_13_gram191_right_eq box30493_13_gram192_checked box30493_13_gram195_checked

def box30493_13_gram149 : Tree 12 := .split 1 0x7032 3 5 (-50342003818984) box30493_13_gram150 box30493_13_gram191
private theorem box30493_13_gram149_checked : box30493_13_gram149.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram147_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram149_run box30493_13_gram149_left_eq box30493_13_gram149_right_eq box30493_13_gram150_checked box30493_13_gram191_checked

def box30493_13_gram147 : Tree 12 := .split 0 0x0 2 3 (64933217643737) box30493_13_gram148 box30493_13_gram149
private theorem box30493_13_gram147_checked : box30493_13_gram147.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram147_run box30493_13_gram147_left_eq box30493_13_gram147_right_eq box30493_13_gram148_checked box30493_13_gram149_checked

def box30493_13_gram9 : Tree 12 := .split 0 0x0 3 5 (-73001715535640) box30493_13_gram10 box30493_13_gram147
private theorem box30493_13_gram9_checked : box30493_13_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram9_run box30493_13_gram9_left_eq box30493_13_gram9_right_eq box30493_13_gram10_checked box30493_13_gram147_checked

def box30493_13_gram206 : Tree 12 := .split 2 0x71207032 3 5 (-84331571393968) box30493_13_gram207 box30493_13_gram212
private theorem box30493_13_gram206_checked : box30493_13_gram206.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram205_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram206_run box30493_13_gram206_left_eq box30493_13_gram206_right_eq box30493_13_gram207_checked box30493_13_gram212_checked

def box30493_13_gram205 : Tree 12 := .split 2 0x32657153 2 3 (116494731403394) box30493_13_gram206 box30493_13_gram223
private theorem box30493_13_gram205_checked : box30493_13_gram205.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram203_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram205_run box30493_13_gram205_left_eq box30493_13_gram205_right_eq box30493_13_gram206_checked box30493_13_gram223_checked

def box30493_13_gram203 : Tree 12 := .split 5 0xb3723120326521539532 3 5 (-95661427252296) box30493_13_gram204 box30493_13_gram205
private theorem box30493_13_gram203_checked : box30493_13_gram203.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram202_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram203_run box30493_13_gram203_left_eq box30493_13_gram203_right_eq box30493_13_gram204_checked box30493_13_gram205_checked

def box30493_13_gram227 : Tree 12 := .split 2 0x50737032 3 5 (-61671859677312) box30493_13_gram228 box30493_13_gram237
private theorem box30493_13_gram227_checked : box30493_13_gram227.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram226_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram227_run box30493_13_gram227_left_eq box30493_13_gram227_right_eq box30493_13_gram228_checked box30493_13_gram237_checked

def box30493_13_gram226 : Tree 12 := .split 0 0x0 2 3 (117189441573045) box30493_13_gram227 box30493_13_gram244
private theorem box30493_13_gram226_checked : box30493_13_gram226.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram225_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram226_run box30493_13_gram226_left_eq box30493_13_gram226_right_eq box30493_13_gram227_checked box30493_13_gram244_checked

def box30493_13_gram225 : Tree 12 := .split 1 0x7032 3 5 (-50342003818984) box30493_13_gram226 box30493_13_gram251
private theorem box30493_13_gram225_checked : box30493_13_gram225.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram224_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram225_run box30493_13_gram225_left_eq box30493_13_gram225_right_eq box30493_13_gram226_checked box30493_13_gram251_checked

def box30493_13_gram224 : Tree 12 := .split 0 0x0 2 3 (132194739960944) box30493_13_gram225 box30493_13_gram262
private theorem box30493_13_gram224_checked : box30493_13_gram224.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram202_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram224_run box30493_13_gram224_left_eq box30493_13_gram224_right_eq box30493_13_gram225_checked box30493_13_gram262_checked

def box30493_13_gram202 : Tree 12 := .split 2 0xb2639832 3 5 (-73001715535640) box30493_13_gram203 box30493_13_gram224
private theorem box30493_13_gram202_checked : box30493_13_gram202.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram202_run box30493_13_gram202_left_eq box30493_13_gram202_right_eq box30493_13_gram203_checked box30493_13_gram224_checked

def box30493_13_gram8 : Tree 12 := .split 0 0x0 2 3 (102184143185146) box30493_13_gram9 box30493_13_gram202
private theorem box30493_13_gram8_checked : box30493_13_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram8_run box30493_13_gram8_left_eq box30493_13_gram8_right_eq box30493_13_gram9_checked box30493_13_gram202_checked

def box30493_13_gram0 : Tree 12 := .split 2 0xb1655061 3 5 (-118321138968951) box30493_13_gram1 box30493_13_gram8
private theorem box30493_13_gram0_checked : box30493_13_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_start = true :=
  Tree.checkToFrom_split_eq box30493_13_gram0_run box30493_13_gram0_left_eq box30493_13_gram0_right_eq box30493_13_gram1_checked box30493_13_gram8_checked

def box30493_13 : CoherenceTree 12 := .box box30493_13_gram0

theorem box30493_13_checked : box30493_13.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30493_13_gram0)
    box30493_13_start_eq box30493_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
