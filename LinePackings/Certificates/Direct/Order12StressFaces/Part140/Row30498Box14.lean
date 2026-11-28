module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram186
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram219
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.box30498_14_gram220

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_14_gram15 : Tree 12 := .split 2 0x65a776a2 5 10 (45693012730526) box30498_14_gram16 box30498_14_gram23
private theorem box30498_14_gram15_checked : box30498_14_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram15_run box30498_14_gram15_left_eq box30498_14_gram15_right_eq box30498_14_gram16_checked box30498_14_gram23_checked

def box30498_14_gram5 : Tree 12 := .split 0 0x0 2 10 (-93654743833776) box30498_14_gram6 box30498_14_gram15
private theorem box30498_14_gram5_checked : box30498_14_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram5_run box30498_14_gram5_left_eq box30498_14_gram5_right_eq box30498_14_gram6_checked box30498_14_gram15_checked

def box30498_14_gram41 : Tree 12 := .split 4 0xa38232a0a382a072 5 10 (79522313674159) box30498_14_gram42 box30498_14_gram51
private theorem box30498_14_gram41_checked : box30498_14_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram41_run box30498_14_gram41_left_eq box30498_14_gram41_right_eq box30498_14_gram42_checked box30498_14_gram51_checked

def box30498_14_gram75 : Tree 12 := .split 0 0x0 5 10 (71064988438251) box30498_14_gram76 box30498_14_gram83
private theorem box30498_14_gram75_checked : box30498_14_gram75.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram75_run box30498_14_gram75_left_eq box30498_14_gram75_right_eq box30498_14_gram76_checked box30498_14_gram83_checked

def box30498_14_gram63 : Tree 12 := .split 4 0x876265a782a575a2 2 10 (-82842013571265) box30498_14_gram64 box30498_14_gram75
private theorem box30498_14_gram63_checked : box30498_14_gram63.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram63_run box30498_14_gram63_left_eq box30498_14_gram63_right_eq box30498_14_gram64_checked box30498_14_gram75_checked

def box30498_14_gram99 : Tree 12 := .split 3 0x50a850a2a072 5 10 (87979638910067) box30498_14_gram100 box30498_14_gram111
private theorem box30498_14_gram99_checked : box30498_14_gram99.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram99_run box30498_14_gram99_left_eq box30498_14_gram99_right_eq box30498_14_gram100_checked box30498_14_gram111_checked

def box30498_14_gram142 : Tree 12 := .split 0 0x0 2 10 (-77435648440010) box30498_14_gram143 box30498_14_gram150
private theorem box30498_14_gram142_checked : box30498_14_gram142.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram126_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram142_run box30498_14_gram142_left_eq box30498_14_gram142_right_eq box30498_14_gram143_checked box30498_14_gram150_checked

def box30498_14_gram126 : Tree 12 := .split 3 0x65a742a775a2 5 10 (87979638910067) box30498_14_gram127 box30498_14_gram142
private theorem box30498_14_gram126_checked : box30498_14_gram126.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram126_run box30498_14_gram126_left_eq box30498_14_gram126_right_eq box30498_14_gram127_checked box30498_14_gram142_checked

def box30498_14_gram98 : Tree 12 := .split 3 0xb7628762b2a5 2 10 (-82842013571265) box30498_14_gram99 box30498_14_gram126
private theorem box30498_14_gram98_checked : box30498_14_gram98.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram98_run box30498_14_gram98_left_eq box30498_14_gram98_right_eq box30498_14_gram99_checked box30498_14_gram126_checked

def box30498_14_gram62 : Tree 12 := .split 1 0x76a2 5 10 (79522313674159) box30498_14_gram63 box30498_14_gram98
private theorem box30498_14_gram62_checked : box30498_14_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram62_run box30498_14_gram62_left_eq box30498_14_gram62_right_eq box30498_14_gram63_checked box30498_14_gram98_checked

def box30498_14_gram40 : Tree 12 := .split 0 0x0 2 10 (-93654743833776) box30498_14_gram41 box30498_14_gram62
private theorem box30498_14_gram40_checked : box30498_14_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram40_run box30498_14_gram40_left_eq box30498_14_gram40_right_eq box30498_14_gram41_checked box30498_14_gram62_checked

def box30498_14_gram4 : Tree 12 := .split 3 0x70a676a2a082 5 10 (62607663202343) box30498_14_gram5 box30498_14_gram40
private theorem box30498_14_gram4_checked : box30498_14_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram4_run box30498_14_gram4_left_eq box30498_14_gram4_right_eq box30498_14_gram5_checked box30498_14_gram40_checked

def box30498_14_gram3 : Tree 12 := .split 0 0x0 2 10 (-72029283308754) box30498_14_gram4 box30498_14_gram157
private theorem box30498_14_gram3_checked : box30498_14_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram3_run box30498_14_gram3_left_eq box30498_14_gram3_right_eq box30498_14_gram4_checked box30498_14_gram157_checked

def box30498_14_gram178 : Tree 12 := .split 4 0xb76265a7b2a575a2 2 10 (-77435648440010) box30498_14_gram179 box30498_14_gram186
private theorem box30498_14_gram178_checked : box30498_14_gram178.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram177_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram178_run box30498_14_gram178_left_eq box30498_14_gram178_right_eq box30498_14_gram179_checked box30498_14_gram186_checked

def box30498_14_gram193 : Tree 12 := .split 5 0xb862b762b7a5b2a582a5 2 10 (-77435648440010) box30498_14_gram194 box30498_14_gram199
private theorem box30498_14_gram193_checked : box30498_14_gram193.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram177_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram193_run box30498_14_gram193_left_eq box30498_14_gram193_right_eq box30498_14_gram194_checked box30498_14_gram199_checked

def box30498_14_gram177 : Tree 12 := .split 2 0x876276a2 5 10 (103783449305733) box30498_14_gram178 box30498_14_gram193
private theorem box30498_14_gram177_checked : box30498_14_gram177.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram163_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram177_run box30498_14_gram177_left_eq box30498_14_gram177_right_eq box30498_14_gram178_checked box30498_14_gram193_checked

def box30498_14_gram163 : Tree 12 := .split 0 0x0 2 10 (-82842013571265) box30498_14_gram164 box30498_14_gram177
private theorem box30498_14_gram163_checked : box30498_14_gram163.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram162_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram163_run box30498_14_gram163_left_eq box30498_14_gram163_right_eq box30498_14_gram164_checked box30498_14_gram177_checked

def box30498_14_gram162 : Tree 12 := .split 1 0x92a7 5 10 (111129934465491) box30498_14_gram163 box30498_14_gram208
private theorem box30498_14_gram162_checked : box30498_14_gram162.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram160_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram162_run box30498_14_gram162_left_eq box30498_14_gram162_right_eq box30498_14_gram163_checked box30498_14_gram208_checked

def box30498_14_gram160 : Tree 12 := .split 0 0x0 2 10 (-93654743833776) box30498_14_gram161 box30498_14_gram162
private theorem box30498_14_gram160_checked : box30498_14_gram160.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram159_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram160_run box30498_14_gram160_left_eq box30498_14_gram160_right_eq box30498_14_gram161_checked box30498_14_gram162_checked

def box30498_14_gram159 : Tree 12 := .split 3 0x70a676a2a082 5 10 (125822904785007) box30498_14_gram160 box30498_14_gram219
private theorem box30498_14_gram159_checked : box30498_14_gram159.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram159_run box30498_14_gram159_left_eq box30498_14_gram159_right_eq box30498_14_gram160_checked box30498_14_gram219_checked

def box30498_14_gram158 : Tree 12 := .split 1 0xb7a5 2 10 (-72029283308754) box30498_14_gram159 box30498_14_gram220
private theorem box30498_14_gram158_checked : box30498_14_gram158.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram158_run box30498_14_gram158_left_eq box30498_14_gram158_right_eq box30498_14_gram159_checked box30498_14_gram220_checked

def box30498_14_gram2 : Tree 12 := .split 1 0xa062 5 10 (96436964145976) box30498_14_gram3 box30498_14_gram158
private theorem box30498_14_gram2_checked : box30498_14_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram2_run box30498_14_gram2_left_eq box30498_14_gram2_right_eq box30498_14_gram3_checked box30498_14_gram158_checked

def box30498_14_gram0 : Tree 12 := .split 4 0x5497a397a2866082 2 10 (-115280204358798) box30498_14_gram1 box30498_14_gram2
private theorem box30498_14_gram0_checked : box30498_14_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_start = true :=
  Tree.checkToFrom_split_eq box30498_14_gram0_run box30498_14_gram0_left_eq box30498_14_gram0_right_eq box30498_14_gram1_checked box30498_14_gram2_checked

def box30498_14 : CoherenceTree 12 := .box box30498_14_gram0

theorem box30498_14_checked : box30498_14.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30498_14_gram0)
    box30498_14_start_eq box30498_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
