module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0103

private def images : List Nat := [
  0x53002940c82be069a0027a98401a04129cc9a20e918804094c6394220106940101288c44cee0088c339335c00c00a0a320af9b22f010ea4080412a6c43cf19ba2c010ea40a506bc483a8809322f010ea4098e9c4043a90293a2c010ea408007b0043a90201882741486cc80628c27a2502024a309a883902928c0611d0201d0119726a0023110a7323212a48201a68388c7026a3091110212221af3a80471942821b21018a322712bd42930c071130019c44098a8ca487c44a3b0808180e6cc891ac40520d28bcad10112341ed2ac087c44a3b08040a4a0122c71880628487ca0640a70011ea61880928486c1c620250121ae598043399382c6920152121f069848940065b98412a48019b071004530469ba083004e64910591d2818804094c100c8549f0610023308a74a2814248301446395280880419cc1224a0122c71942448048b1c6011c650a089326b1b20e49006018448394c4c98024cce5c1020090a0122c718d09b840611480124a11a2c72002820047a98600886521d06c880530469ba081200e84ccb2b44a02250334af008864418e5c84802a12230ef0104a731113cc80638469c1680104a6490f3c48c7024a3091101186509c884840228c8649f030090121d26a8047098a32251100c822a127b040220d0549ae02a0220106730001188e4416c711930197040840740889b4ea03244309488380e610c2522501224a3018474206748026a14471a70009a8511c6032502246b730069c0482ad02940066b96400a0e0196c490061120e5313301046639105cdc034c8c82c695324220106839c6032132246b101483424f2b440440ce934ab000ce2320b1a4404194473232611c0928c2444806194272212008c48218a7cc02411c653233231409b84682480628c29220e019c44098a94000610c25220e0104c339534c00454c4663a08011931196e8224c201f15a4677b0808cd6919dea202336246763e33200c242a4c2015172467928807c58919e5148dcc510069b0807c56919c40228ce4426c4080433a136ad402304674248049448bda71a4c40098a93e2931002629f28a640230465ba086008e119709200e30a336aca95ba70618402240c30a3372ca9,
  0x3426e0112c50a2c00a4a320af00a13239693b0062304a74e280124a309e86c004628c28a1f243e33128ec2020e01972120ad00984341c95ca4f6acd01a48003046241125b8005448c79c6964e2f010ea409d38b0043a902945ec010ea408d2838044b14201250121ed59804938468ada87180c9c4891ac80531d389c6964d4220106838805459379c69008d023a4b4b002731449a4f1010467410d5cd8054c8e89c690088e341895c80c5088041a0e030068b8482ac04119d04496c0088e341736a080731523c50201206509e8930068104a732482026e530f1408808b1523bd0253c029c0c82b404719426a21253c02940c82b4c06bc482c64a009443392c9c0049b0465ba0850a6c0112e81804341d36ac6920191548ef408808bd523b50240a700196e61102940065b98464402928c82bcc06bc482c66a009d33412b2b4028b8064b14401250121ae598ce9c0026a14412a50019ae490489c0065b98454642201067304043d522c4ec74e06201025300274c8c4c4ea12a482020673002839444b0f301206509a87c98e00a4a320b1029d011a6d2a1cb01a70120ad]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4120 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 4, 1, 0, 1, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4121 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1, 0, 1, 0, 2, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x2287d02481103a51c074a341e0bb834bc706a0b60b2e54167fd02481203a51e0404c8063248000b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4122 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1, 0, 1, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4123 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 4, 1, 0, 1, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (62, 0x521248903a01207aa1a0100340ab06804b0d030c1a00e834023068195148494270fc4484108883fc100660200cc4340ab88033e10067e1a061c401a08681961006801f21782c1d08583a30b0744160e942c1d206041e0b07ae160f642c1ec0680390d00701a00dc3401e86803c0d008a1a0110340218680490d00901c1050340b20681630d02c41a0640340c786818e0d03361a06682c3e60587ce0b0f9a161f402c3e7860d1b0b1046162090283200487e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4124 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 1, 0, 2, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4125 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 2, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4126 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4127 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4128 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 1, 0, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4129 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 1, 0, 2, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4130 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4131 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4132 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 1, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4133 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4134 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 1, 1, 0, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4135 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 1, 1, 0, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4136 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 1, 0, 2, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4137 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 2, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4138 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 1, 0, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4139 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 1, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4140 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 1, 0, 2, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4141 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4142 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 1, 0, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4143 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 1, 0, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4144 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 1, 0, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4145 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4146 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4147 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4148 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4149 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x1e13903b6dec72d170d8bed1a9398300af86057c0c9d6518160e2e68b85988a8add65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4150 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4151 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0xae81a15cebc2b9d7a87a7ad0a553a14aaa4190fc81a54cfe60115d0272ba0507c4d94f729c1e4f423ba0f0777130eadbd1cef0839b4565e0898b71fd1c23fe37d71e5944585cd3011ab7036d4ae6b431cd086a99b30c3268622cc500a4c9791594729326663baf08aca218403d293320456520bc10e9499322e0b8c5b8e508aca294998f2b8fee5264c0ae40a16485b2b902a556678a4c9a1429012762aa46ad949b1bb129e1c21414c4860848d1cb9159462125744282c8801f20fb2cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4152 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4153 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (51, 0x83225576eb7aedd855da2ccbb4629708cb2dc22f5a040ab408ad640131f135858305eae391518a41a314844629028c5201582912b0523554748aa8f095213c2996784e33f6a5a70947035a802df2f0a049f153d38d0026de474cb6f2996e1d2f1ee96e3dd2f04445b8f98b82e5252ec12356ea46ada92724711a39b48ad0e468e14cd98723f33547e46c8c52091606222710f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4154 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4155 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (62, 0x1bcdfcb711296e2282c5a62db8ea2b71d4b3f981eda0610f6b15b661b03dac647b9441af5ea1dd00b3bb7ced179f98b4c09cda212dc53e708368e14a5935b601733fad45138d042c19b2f63265ca2cc4a5a511c345e6562ce68c59cc186fd433c47066bb8cc37eacbc02e96e2622e09665b8a2d86fd532addd64cad6c59ce58b39b935db5254770c676798d1afb167365ee7c6c59cc89b1b7129de02340564680a08d017b0dfa9602ba0c08b357c23aaf73e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4156 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 2 1 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x73108cee2151dc42abb50ab7524dce6211dd2490b9884472252ee62105cc421b9884272252ce44a55c493638309f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4157 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (95, 0x46acfa90c6111a3577cdaf147a47224d455120dd95359a572868ae50dc91c6c25310c46acf494bfb11a3569acb30f31dfa76b9cced733a1c639375cd6477105025df4629133e8c9678ce995c9b59dae713b5cca76b9bced7319cb377375cd26b2ed4cc7a69884772f9016473a94b27f47b5bf5239d422cfbfca9f2a94321326762e48e7448e75190ccc6779a664330ac7d57a8e61f1126a2d36e20c3e9e687d70d1a21b632814c5a6c75556ff143e1224d43c3e9e487d3cb11a30e1f5c2c30d9c853be4ff9c9e1120a41e2162e071e5b8d14b82dc416c7a81bf8300b8ccae44ebfe7292b91705722e58d14bbf69682765de46ad0094cce91a35b2346a8fa9939f36b93e6d717b5bf6f5b491e6cb33c73d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4158 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 2, 0, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4159 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 2, 0, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x66b35b5466099accb16dff42f008a5b7fc4b824a9704972dc008c37fd6e971eb1674426c4935288d08d000919ff7233ff846801d86ffa5cec9bb85ce16ea37a9f20d2f73e7b6e7bf6a2162d442cda885ab424e96849cad0939d987c8b30f93661f1e24ed9c49db4afb22e526646bb2b4592a6b4db64f597e16c95e426cf7ab11a0719402e3280546500cafb230526672c26802aab815621f11276ae24ed657d9192933375d8aaab572756ae4cacbc9b56b0608acc014993c66ddd84565f6a8cbe94999a2e06e45c0dd88acc09781902932765c1658b82cd16e02c22b2fc5266c0a4cd71499992355c44d894aa512991a2852344ec4689f88d14711597f293330f6ba4aa362a3dade27ada654f91fa99a20d2b2fa),
      (61, 0x60ab3cc0cecd146bb958e7956ac17c0cecb1277a136dea592a88b257e09b400632806c5a6c45556fd143d3224ef1402e34ad5ccd5ab10ab56235faae77fce5905b2160f00997036e2dc08a5c160e0b64340dfc5805c6a46ab1aa500d91a23623445afa97f5ed7445bad737b5ba8f5b496f96913c73dd2dbf525b7e98b6fdb30e024bbda3d7a9a1eef68fde2c6b89330f12662224cc0d76afaaec55777b466ef68e565e4ead5154c37fcd8b3a3b16740)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0103
