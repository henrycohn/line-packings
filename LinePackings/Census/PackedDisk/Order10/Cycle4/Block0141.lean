module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0141

private def images : List Nat := [
  0x12010335657c806209527b608008866452b9b804130ce5a6321200a232277c8041290f69e3230050434ab9b802311914be4a1008853ced9c20e018486957201844545e99b004119106ae6e00082441ab71804119d35a62c00004624677a8041224f69e2a0100c545e71a542600904cde62380c54e271a406209528bda82018a9c4ef40804138d06ad3330202434af9a84041a0d2ae6e23013545e71a6067008c4cd42838c0129b34908063a691ae060104c545e74cc80609513be4801142441b3718488008c7cd668cd2c200c253dc0242691ada600940239316980403a0958cec12900341b371002311934c5ea0090453cf19b18e9808a3c50261012725633c404031c958cf11214023a336980471a135b5026380454e271a4d07008c4cd429a5d0200466ac0a208d09b5e89262e200466ac807326919e2a008c474d698b004309126be2a9a62e200466ac0411a136ad2e00944644e99b80e21848935700088674d2b6c0ce8004a6cd249c52c200c253d429008e4c5a6019c02313150880508ce8cda840a003397361080608d05cde8019c0129b149002400ce5c58474d2c200c2544114b0803094f000c0129af490004b0803094f20186121f25c080509127b6068cd8e200465a6337b08011969008c454a2f6a0024008c7c566045ec200465a651638801196964e2e200465a6517b080119690008233a2b6a002219938a56e001ed40806594007b0801196900002534e920000030801196900002434ea201cd941023008a01844541f36a0040090e6c5660104a43cf19b000100cc4bd446cdf0408c022a4e6c1023008a00082339716a002311106cdea935f0408c0229af8c9023008a9c5ea200c24360d7c9023008a9b5f0408c022a517a8803090d8b5f2408c022840341127b4ab935f1408c02280d7c5023008a0184464d317a9028008c7cd6620142441b371a327a8803090d7c9b0408c0229f28a8803090d6c9f0408c022804508ce8cda88cdea200c2434107a8803090d122003397361004608d05cde86c1f2408c0229f06c9023008a035f0408c02280e6c1023008a045ea200c24360f6c9023008a03e2a200c2434006b9023008a001ea200c2435b27c5023008a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5640 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 1, 0, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5641 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 3, 2, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5642 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 2, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5643 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5644 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5645 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 0, 3, 2, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5646 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 3, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5647 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5648 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 0, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5649 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5650 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 3, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5651 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5652 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5653 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5654 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5655 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5656 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5657 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5658 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 1, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5659 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5660 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5661 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5662 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5663 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5664 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5665 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5666 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5667 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 3, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5668 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (25, 0xa43d82606f8981d2251900886832119a0787951d04906c63f19c52c584cd150bf42068907c56048796101a20406850ec5e03315b0bc54c2068707c55c1309903c26000798)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5669 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (38, 0x461c6d1871a461c6494649461c5d105e943c3e50409a3e1c70f871d351914c8759381c98d46483c1eb0e07253b1998d464635191c3b1720ec5c42f1550ec5c02f156381c90e0723381c88d8718351910c8752321d603b16f0ec5b82f154301484b875a2cc5d8a8545)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5670 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (4, 0x260778886074b0de123093)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5671 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (4, 0x53c229406814e01b9330e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5672 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (2, 0x57c2395308c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5673 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5674 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (26, 0x260704981d5704595b92766c216d8928e624a3d8928d1d04c980811602049a817769c4ad9b18b6449b18084160210989297624a5580844624a59808435fc6e5742ac5bc2c1630a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5675 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (25, 0xa43d9260724981dd29209098a4a291fb23581b1d04ae2e8f669c628584ce150c022608a86d072149598238da04b5f7fcb19f321479d075eecc379d07ddf0bc75c349c9d2a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5676 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (75, 0x33dcffdd978b6e4717bb1e3623a88ba40e35845b68c6b59d0ad6742f59d0999720e099c2cf748f52a4dd390074e3e8d052b23d0e8b01e633dd2acf749b11e37cca4cb2d8bfc976131ea52c4a8cb08a43c11faefe704ae6e3a3584616134ed1ccd8d62aa85455bd882aef384b8cec6357c51638e454b5bb6ac7ed0c38b442de35730b330faccc0479cf5ab3338b01d6ab9b8faccce6ad2d5a96c2a9d99ea4a4b68acc596a52a5a9428d62b28545d9ea4ee41b4996a52672a369aa88e66a0796a5225a94094715a4ea24906d223dce2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5677 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 4 2 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x37f326)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5678 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (7, 0x390b02e13343902b975c34f8b0c0e10e4d630a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5679 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (41, 0x3fd3717bb1dff1a26b68c8f59d31996a97e0bd6d38f9fec9bff82f67d936ecb62d7d4bdff52f9708a4ebf9c0eef383f28f0c54b58f0270bb8bf179cf56ad2c6ec66c69292ea2b31272a34eb691ba1abb93a878981e4262948542fe812d75df0b9260781c116d6e49d79b10d6449ad6f0af)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0141
