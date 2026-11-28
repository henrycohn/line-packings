module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0741

private def images : List Nat := [
  0x122165101371994901447de86645239280482054619d65480482054619d65484861015819d69280482056619d5550049204c71a172028a8b2c893ce348d96acdd15100620196a2a2e9a46795d027d1460119120236a298e9a46795c048204a619d599d95b454971002a284861012819d74b8809d58612ad133ad31008b4b2340091271a14bb4aba28807de461220db28807d2461220d4b0808cec612a8f83aa9011833ceca9095681814611c99b0804d5c2342eb9b0804c6c612a8fab8804cd8612ad1ba8807d2461220d332d3100898a9f48b0804cec233aabb004aac0cc921e504ab7309117b4abba8807d6461220dbc9027d1460119171a572004b6a2911b6545de0f418048a8807da861224d9b0808d9461228f61a172004b9228f4b8809d98612a91919d64081561151052f112a493bcadb30804c68612a4fb38804cd8612a9134a8d009057da2a4d4808cd8612acfbd0804c58612a4f00a1671912ab4ab4d8808cd8612a8f9d8804c58612a8f50a17200cdaba69901d6408cca4165a01d6408cc9c165b50804c58612a4f48e9164ec77a88058eb375d278b080bb0808d1461224fab804bc0cc509121a5d5b4d8b81804341d51008b4b27664ea9011c71aef033995100899aa3614aed01a055d52e35993100898a9f4980c2ad9ca441a505257309117b4ab04a173090fab4ab1ae174d5cd918040523722a6d79c6975669011833c6ca5504861012819d703a7651190aa467159103008d7aa5412212200cd5baf589e4f55a856a04089e8f54ec56a040121543008fb32335504861012819d688e69652c55b8c0a28049204c71a17b9e4f546856a040011f7a2a3269c6900a76619d0aaca97d0049204a61a178d8807d1461224d142ab019c54cecc950048204a619d7bc8048204a619d5048048204a619d5bd0807c9461220d8a84861014919d703aab11a092b6f233a172004b6a25412212200cd5bab6bbe2754a834b0801215281814611d60308a71854922170284861012819d533993100898aad4012cc119c99d57003af311a09aacad628487101491a17b284861012819d5139103008d92a96141123008d7aa96b8e0b4d5cd918040448a61854921d70588a61852821d533a572004b6a29113114200d17caeb5444861014919d7b023422a6d79c69332172004b9228f12a12200cdbbaa913112200cfbc2ab349d6408156115105a0e408ccac965a02f112a493bcad5584861012819d5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 7 46 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (90, 0xe1c531c38a938714670e294e1c511c38a838714070e2a8e1c521b8f0422872840a8808a1c711439320543c01308801561002aba22872e450e70815139aa5f7325c0e638b040260e002ab131c5805f4aa8b04a915025e28301e4e805c0155e92bb7322873a40a8a07c3b20e8c261d184a3e1d887c3c60e8c3310a3642146c46db030db4b000979c012f346032b8c0654180ca4301954582e40b05c60d4d2a14ad702343d8851b810a35c20e328561a382c2de12e7822146d4428d60838c50f7e361efc7c3df8f07bf1d0f7e3820e30c35349052b3d0f69dc1ed3b43da7607b4ef0d50a814ae3c23440004bf200967400a93c19e3202c2dd02c620012fbc0259b802a4c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (58, 0x1320ef9608e4473a7c8e74cd1ce96a39d284b17fc8a2c7104c079f95b9413008826014fcad31f95a74130187e566d203589d874e3b0e9e8e74ed1ce97a39d2a473a4a8a2c6d1ce9d239d3d473a7e8e74c51ce96239d2e473a4e8e74a51458ea28b1e4130207e56cd04c032098073f2b40843dad04c0720980d3f2b6e7e56d904c00a09800413006826008fcad11f95a43f2b4682602d04c051f959a3d022a761d44ec3a81d8752)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x386f4cedaaac8ada02928ae4f7b9e412c64813fe3ae9e122b67aa4a1bd3dee6b9333822b684a4a2e13dee9904b1b204ffce15a713df0c115b094f7c24456c313df09915b114f7c2a4a8f7c951eeb728226c97b2d92f69a9141b41ed838a33270dde8e28cb1c3777676b7cced7559da4fb2b4a320960e409f10825821027c162d3a4bc8c6979d74915b4e6052c8bcebc53dee71c379b386f3c70de58e1bcc9c3795386f3a70de4ce1bcf9c3797371cf6a239413de861027e1511cc09ef4254472e27bd0a204fbeb0ee094947cae8728525162a239b93de85a7bd91204fce6a97d569976ac3b9358772ab0ee5149519a88dfd5250e8acfba959f7596092c2a049250603555077a928ba511c724aedf13dec91027e8),
      (2, 0xe1bd2bc8cd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 8 183 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0xc39712e15a4dc2b48dfd722c0e41c4567d6feb91de71f822b3f1771c72e6a9d5cd52eb71215543cd2a87bada282c957c616591058b2275963b6b0cebf5c8865a91965688abaa1e67429a4e7ed831c5155a9868d4fbe34e28a933b586676b0eced6a6945d3d190e7a321bf42a14a7ecf61049df9c78c5358c24824edccc64197a83ebc8ce1791912f3b0a998c72bcebda5ea0e4bd41a5e75c52f50625602849cc24888eecf53685ea6d23d4da27a9b4af53699ea6d3c5c6f28b8de1171bbe4630ec7455a3b0ef6761df0ec3bf46cb4d7a9b50f536a62e3789d877d8844070a8cc615198228b288744350a8cbe0e30faf3afb838c3cf538c149438400bf97e7270fce4e9f9c9cb5232d7d189cf538c579194302966),
      (74, 0x15a160ab42c2df7ad0b107db750696d41e3568578ad0af55a15f2b42bf5685806a97cf6a0e3ec2018d61ed7a87dc34cad4e99593d32b29a65670ec3a6e8c387ce52cb6867125602961caa0cdb54ce4e04c8ad1ed099e19fb1d441294acb219b1644db2c86181c83d8b225915a37cac5c8edc2b6cb1d25e71ee22d98c4568eaa5abc606f7420944538fe56f38f6904a48bb8e497354f2ee38ddcd539b9aa5f7354b671fc45cd53820948d3319025ea0f4cc63897a8372f50672247863890faa1e618a2552a8799550f72aa1ee98a254ea8798d50f73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 4, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (11, 0x1ce522b94970f12721e12983c49b1f89371f09667e12cc7c259b384a61709662)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 4, 4, 3, 1, 0] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (13, 0x400839e7284bc49c7f84a587126c6e24dc5d05447a0a8cf41517e82a4dd0548384a58f0961c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 4, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 4, 5, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 5, 2, 0, 4, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 4, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 5, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 5, 2, 0, 4, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 4, 4, 3, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x750669)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 4, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 5, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 4, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 5, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 5, 5, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 5, 5, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 5, 2, 0, 4, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 4, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0741
