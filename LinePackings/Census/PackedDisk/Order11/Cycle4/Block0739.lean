module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0739

private def images : List Nat := [
  0x1224d01a0bab88a1224401ab0730489548032e0e60806851444b992ab0804ce2a79c60119ca221b0951cc201359aa2718948a18049b1d012a553008963a0022a86121b2838024488032e0e608c0255cc8cd2b1100642993a45e61008e822926aeae9adb031002408c02220e9d56d0008a408d363a02200d042a927b40233144455d094e3470d2c01147118049b9948a5720114811a8c740c400aac53e334d004520469b1d0040c29d5af2ad264080d95151794c4009cc552334a80462046aba12310029b1547c522200d4532698be4244080355cc54e155b1c64080411006929898d1e07184ca4cab8a6824488032e0e64d948adc6200481100672154941a65080d95531796802304672e70448024308a3c68ea008a3090d941c0a30938a5e71acc8101b2aaa2f2988014554935e9138c05d66c8a4a0408d4935657c4f19b1f4500482c1d54808c3cd42300486114f8cea071190aa4e35c902550c024d8e825959b880508d011804aba714adb2552202306971aa684c40225cc501847526958cf130048611557c66f8d1479b00448c460120eacd2b6984024112a3dab02046942a56bd42200d2551317b4440194ca2671798024308a8d26e6008a30915941cd955f04088032cc01218453e91988c0241d54cd6d9aa9161008119c0119c4441b5929b47c648110065d5538b080408ce049af82044019600090c228f19b800228c243650701538b080408ce11804ab26f8a5623008e656334ac440190a946af688066208a7d250300486115593e2c01146121f4941f2ac5a811006588c023993a452b118049b2347a5639a5d1a300451e2c202754b963380cea89102b64a0119112a877c90065262338ab82202448c02514c70e71626ae01965819d51009362902011903392bac98e202754c1633808a789126d60612a91011899b8c2019ca23131a4a8e202334b563381c4046696ac67019d3100916290054a20230697180c202334b963388066208a8be921008c419d35d602019ca232698d28c202334b96338048918048a98e00952300914b1c20114e332299d402012487c4ed5a804608ce9d6083100262a8f8cd32122860122a63aa674c402458a4188014d546be298b2935100e30902200d464d698bc440198eaad33898801315493e2911006532754c5e2200d4546697b40c309f49957148102341d52b64a1100682a497d5b1a4d6c71902010440194c9263578880321507d66d,
  0x46510234d6e80910a90069b98a01194408cb7424022a8811a6c7404a8d4803490e655c4046696ac673008e509156c2557100c9a60b19c80128ce64d3581002519938a6aeab0808cd2e58cf562a602386981a6aa440460d2e331549808e1a60671a151009362902442a60124a63a468340243e8a238c024a151ada812a55200d04398023a34509a644802552067248c90804538d06a255012136284f3228810090950ef6ad0201212a9ded58952a90066a20e5567161008119caa4e2c201023388033902545949008c8d142719123008c50915742420114c33a488540474d8a140c8a51840267153ce301a154094e2324810086849f46ac80120cca455371002438cca2a33328406ca898bca08b0959a5e71aea24488032e0e618801458a951e9038c29d5706953034aa4009e853173ac0697008c39802551c48a59301848742455d58aa4a20230697181464c8a88cef41a15680487c944008d05110d7ca8e81013aa5ab19c403410a24dcca1802541c49a595008d22290f8d18a011c811aad8480233944455b090004620469add011006a29899c5ed7557281880120c2012b043e4d5a9949808e1a606308048490fa356230092839355b5424508033650709127808a8d18633a1510093629007118234175922ae6ae503100240046811487ca8c01152309158398244aa60122a638d28340243e8a219d4988048b1481424b019c9ab082921a034175711f06ae9231002401cca88d02ae48]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29560 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29561 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x4273ba1a3f690c962b87d05c82e84561a3a290d1fb505d08443a80da17422a0d1fb3864e88c2e8452121f1b0a0da18487c742253b41139fa070dc48302f54143e8209169903051a0148d20043468000a2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29562 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (64, 0x2137a792cf7cc84de9c4641032a8c6a8f17a48967be44278912322b38f0fdf078bf7c3f6642293440119040854c4e02a626f28ace3114fd5c54c4e24e5aeb1fb2fc8a989e454c4f04d105f153142109e26854c5064b3dfd213c4c12064f054c4fe4645662322b29157e3c54c50c42789e153143909e26c54c50a4015331fb3688c0555474d3243c651e1d34c88a40ee46c088a38069614820d0e01a546c08883505c01903218d80e886a0b8632064418089f8bd699c58b4122a62881481f389c14e44a1b9e22031c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29563 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (91, 0x84e780347f78145f900ea211849dea8347f74143f5852a6cc970cd981c814e9f334e3f155fa8dfa9c8c8ada2139c90d1fdd9191c55410b2ea085984fa20fa7ccd44b866a25c441f4ec2cc262249937118e98892523238a25cfeed168e2a8f2abf2e19a7231fa9d168ada2c39c9232387a556f0d16d0561a3fe10d1ff02556f8d2ab7c89286f348422123cbbc4b8667e8c7ea045b21b1711088b88834882c293e9a8da1c60c9081ba0764172410e22204c62cfc55987d351d3e9a909f4d488f658047e2ac53e9a899f4d45cf273be7b2c092e19ab9e4fa0cec82e040152438224f1d43c1ce6a0d870449d38224e1bc0d306c088c6d031835015f1a01120ca2cd267125c328b351883680c016885f28122e19a296ce9e4b223e0570b95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29564 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29565 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x1a3a430d201a2d159943a80d8b4565c599cd706900d56262b2ae2ae556acd386900c4327e00aa49db0d1c562a92c5d54961c113eb9552596aa4a3ad4e3624a71b33538d9029c6c8d4e3668a719e2538cf1a9c67ad4e33c8a719e5538d88a9c6cc94e363ea71b22)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29566 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29567 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29568 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29569 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x3084655aa1e20d333fe69a686325112da222e8c91e0c672564ae913f998a510cb322665a15f32477258e5a58c439fc6108cc30490597c349cbc23465d0f18ae0803d70401cb60a81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29570 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (68, 0x6108c4c9988964c393d2642f75d0f183f18bc59287a51e463164b166491f911f8c5b8c943f0648ec2488f87592c7092174ab8f23193259069e7127b1d41eb8d3c603251446322ba8fc63998b26dcc5530da24fc871163e58705ab4346b4a169e7d084b988425ccc186e0a08ec69028a88808ee8bf9c565f8c852fc638d7e2293be997c1f0e16ef781a47a88e9bce2c49e2ef76ef70f17608e53a81921d408fee913ba7330e0b9909e1c87d20c963e0713eeeb84fa4192c794e15de664a2713247931be015edc0f486d85a2364d315b26988d70db7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29571 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5d31bc516215634f15ec9442b64a2983247981923bd2c963c1a1b57ab251319923c754351074a9e42b5441092ab7e0955bf164a2683444a09923c86c91dbb648ed5254f26d2a7938fc62607e21a342d3cf25ad32c4278327e312f3f10d0682ac912d69a390ba834c55d225ad36e4278339f3a37909e0d25a935efc62589ca5d00a9846c54c2353d5bf59eadf60a9847854c2322a611d15308e13441765ad33a2a611f7e21984e8504a5ad3562a612196b4e08a984825a93791915d57e313345936b608a7a1347a957e3133c382cd2169e7f394b9f823b264d1ea5e023bac3a698d7e3134bf18985f886a8fa65f17c37c10e9a6326e2655347a969937ce8e9a62dd82356ea047198ab874b5a6b884f06b2f75c87608d0cb5a6cc54c2452d49a9948087cac32ce42a725290258),
      (20, 0x6108c43543c0992c69aba637964a2253444541923c12a54a7064b1e3b25137d923b8f4351184a9e4eb258ab1f8c53efc43aa7e0e9d308461d92c686c963f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29572 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29573 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x29cace6ba44fda6ad57d290e4d9893dcc91dbe6888b8a54f2694e33d4a719e9a30d90a9c613a9251b9461b22)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29574 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29575 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x2fc9b5f9069bbc834cc649652f20d3337d59b3b0ac0b585605320d37f7024c8c834de641a6f720d3359069bec834cdc3596e2c4b02f615815c7b451570879318d8d58c6c6bc635e462d5d8712aa458663f1c331f96198ab70cc7eb8662b0c33158e15507706833381532cae102fdf936feb303255671d6bb2c87d91866afab3777b4f3dbcbf37d59be1aecb2056663b686ad22c20b2d6c2b5f57568dcacc0d1dcd5b8ac2b5c559819ab81f7956dca4edef561598195acc0cbd59c1b6acdeb16c3755b51b4bda1c30ed0e1996460f7b331cf5918412c4b60d615af5afac8fd70a3aab6e52f597e50ab3892d50d8bea66281512c1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29576 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x6543bc73022659743bdca885ae5c75433024879811317d314cbe90e85f43a61980e937d21953e872b72a23cd951031cd8b8e66c986f2a1e35981133b61b7f654440b2e3ab395124c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29577 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29578 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29579 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 0, 2, 0, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29580 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 0, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29581 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29582 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29583 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29584 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29585 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29586 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 2, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29587 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29588 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29589 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29590 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29591 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29592 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29593 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29594 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29595 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29596 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29597 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29598 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29599 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 2, 0, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0739
