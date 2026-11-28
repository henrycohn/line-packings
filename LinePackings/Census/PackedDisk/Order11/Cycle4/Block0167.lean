module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0167

private def images : List Nat := [
  0x121f551010332535100fa458919c4885544038cc9008a94102619d5121d3200d165140232481196ea400454902345947024a246af69c699008a408d1651c071851a4dab2a40e309949c165481861469372ca9310028b152a3d2f51011a4d8919eaa201f28b1233c94403eb162467928807d22c48ce00118811a2b9b80a201f28b1233d448710068b24a8008a408d464dd20114811a2cab9c68548013512544cea90026a24a8090e200d365142200d4531338bea674d020308a84848810065ba8c50910200d37518600914611ea8ccc0121cc24553a89127808a8d1867b0808d26b48ce022a061226ea30cc74c402455440a12580ce4d5840399511a055c90c33aa400a0892a4c201f48ad2338806641047aa55930807d62b48ce2442a6011ea9300c201f28ad23388c0255cc8cd2b3004873094546738a46ea3144018c2011d04524d5a9840469372467819d54080c22a4a0118811a6eac0002290234593708803410aa49ed100cc72092542ac0114e30a4885671a38696008a388c024dcca452b30048a309253e22019904124a7d44401a485519178880355c892a0d7891251010332807a893a45a71a54023248138d0ac8488288071994138c05c28c9a4a6200537328a8a5e022a48130d0ac80454102619d5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6680 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6681 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 3, 1, 0, 0, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (25, 0xd13800e14a40d13790536500314810313ec0b18ef0315780e141c0d136a08100f0811f60530560540c30112320111090b1d22081075071ac70540c50314b80314b50112510315bc01110a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6682 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 1, 0, 0, 3, 1, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (3, 0x52d82123a26100a7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6683 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 5, 3, 1, 0, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6684 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 5, 3, 1, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6685 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 5, 3, 1, 0, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6686 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 5, 3, 1, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6687 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 3, 1, 0, 0, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6688 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 5, 3, 1, 0, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6689 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 5, 3, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6690 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 5, 3, 1, 0, 0, 3, 1, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6691 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 3, 1, 0, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6692 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (75, 0x560b1f1c2c24541ca2523941501af83d2baa2836b042304f1c2c0c2c352e3d2b9e2c352d4e1a904d2ac71c2c012c354f4b33581c2c082c35532c35502c35522c35514915c14626d3422d752c35902c35913d2ba5440a62350abe4230513625c73625d3401b812c35a42c35a53f1dd03a25cd3d2b9c3a25cc2c35a33625c42c35af3625c3380ef72c35b02c359c3625c2350ec43202463202443115c71c2c2d2639c42f2c111c2c122c35122c35112a2f4b1c2bf3286173263e712639d4251b70230040200f871e0a6717281d1c2c1c1c2bee1b34c1190fb7190b98172821140ac4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6693 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (48, 0x560b1c600a5e1c29d15927c35939715d0b60501af95927c51c29d71c39f7501abe1c29d559396d1c29c13d29ab3d39db4e1a5e560b1b1c29bc1c29c05927c25b3c852842265939701c39ea251b4d251aec1c29c72842621c39ed251b371c29c55b3c845f0b075927c75927c41c29cf5b4a121c39f25d0bc8251b42501abf501abd1c29d81c29cc5b3c8359396f59396c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6694 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (73, 0x2818cd2818c42c18042c18012c18032c18022c18002c182b2c18282c18292c18302c182d2c182f2c182a2c182e2c182c6c1378680d2c660d6c660d6b680d30680d2f660d71680d2e660d70660d6f6a0d34281c3b660ded281c31660dec281c50660df2281c3c660df1281c324915c246176c2c18562c18532c18552c1854440a5d2c18663616c52c18632c18653a16cf3a16cc2c18643a16cb2c18623616c12c186d3616c038099d2c186e2c185c3616bf350eb63201002c17e62c17e32c17e52c17e4680d33281c6e660df7281c5c6500fd1e08e1281c7e620077)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6695 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6696 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (17, 0x5927c8593972790d49790d435927c6501ac0770aff1c29dc59396e740ca1740c9f700afd720d3a6f28ff700b0b6f2900071ac8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6697 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (1, 0x200b8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6698 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 1, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6699 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 3, 1, 0, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (23, 0x7b0a577e0aea3616be7b0aca3616bd6809707e0ae9680cfa680cfb680cf37e0a3d680d7e680d7b7b0b6f7b0aac680d8b680d987b0a617e0aee3625c17b0ad57d1a717b0b86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6700 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 3, 1, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6701 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 1, 0, 0, 3, 1, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (22, 0x8612f88109b48109908612eb8109ba8109968612e0840fea8109ab810983820f80820e6d810f2c820e13810eaf820f3d820e59810f6a820ee0820f5f810f84810e70)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6702 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 0, 3, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6703 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 3, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6704 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6705 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6706 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6707 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6708 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6709 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6710 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6711 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6712 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6713 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6714 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6715 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6716 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6717 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6718 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6719 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0167
