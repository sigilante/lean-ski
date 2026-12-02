import Ski.FinBTBase
import Ski.FinBTK.S112
/-! Generated.  Reassembles the S-law chunks: `slawChunk k = true` for all k < 904. -/
namespace MD
theorem slawG_0 (k : Nat) (h1 : 0 ≤ k) (h2 : k < 160) : slawChunk k = true := by
  if h0 : k < 8 then exact slawC_0 k (by omega) h0 else
  if h1 : k < 16 then exact slawC_1 k (by omega) h1 else
  if h2 : k < 24 then exact slawC_2 k (by omega) h2 else
  if h3 : k < 32 then exact slawC_3 k (by omega) h3 else
  if h4 : k < 40 then exact slawC_4 k (by omega) h4 else
  if h5 : k < 48 then exact slawC_5 k (by omega) h5 else
  if h6 : k < 56 then exact slawC_6 k (by omega) h6 else
  if h7 : k < 64 then exact slawC_7 k (by omega) h7 else
  if h8 : k < 72 then exact slawC_8 k (by omega) h8 else
  if h9 : k < 80 then exact slawC_9 k (by omega) h9 else
  if h10 : k < 88 then exact slawC_10 k (by omega) h10 else
  if h11 : k < 96 then exact slawC_11 k (by omega) h11 else
  if h12 : k < 104 then exact slawC_12 k (by omega) h12 else
  if h13 : k < 112 then exact slawC_13 k (by omega) h13 else
  if h14 : k < 120 then exact slawC_14 k (by omega) h14 else
  if h15 : k < 128 then exact slawC_15 k (by omega) h15 else
  if h16 : k < 136 then exact slawC_16 k (by omega) h16 else
  if h17 : k < 144 then exact slawC_17 k (by omega) h17 else
  if h18 : k < 152 then exact slawC_18 k (by omega) h18 else
  if h19 : k < 160 then exact slawC_19 k (by omega) h19 else
  omega
theorem slawG_1 (k : Nat) (h1 : 160 ≤ k) (h2 : k < 320) : slawChunk k = true := by
  if h20 : k < 168 then exact slawC_20 k (by omega) h20 else
  if h21 : k < 176 then exact slawC_21 k (by omega) h21 else
  if h22 : k < 184 then exact slawC_22 k (by omega) h22 else
  if h23 : k < 192 then exact slawC_23 k (by omega) h23 else
  if h24 : k < 200 then exact slawC_24 k (by omega) h24 else
  if h25 : k < 208 then exact slawC_25 k (by omega) h25 else
  if h26 : k < 216 then exact slawC_26 k (by omega) h26 else
  if h27 : k < 224 then exact slawC_27 k (by omega) h27 else
  if h28 : k < 232 then exact slawC_28 k (by omega) h28 else
  if h29 : k < 240 then exact slawC_29 k (by omega) h29 else
  if h30 : k < 248 then exact slawC_30 k (by omega) h30 else
  if h31 : k < 256 then exact slawC_31 k (by omega) h31 else
  if h32 : k < 264 then exact slawC_32 k (by omega) h32 else
  if h33 : k < 272 then exact slawC_33 k (by omega) h33 else
  if h34 : k < 280 then exact slawC_34 k (by omega) h34 else
  if h35 : k < 288 then exact slawC_35 k (by omega) h35 else
  if h36 : k < 296 then exact slawC_36 k (by omega) h36 else
  if h37 : k < 304 then exact slawC_37 k (by omega) h37 else
  if h38 : k < 312 then exact slawC_38 k (by omega) h38 else
  if h39 : k < 320 then exact slawC_39 k (by omega) h39 else
  omega
theorem slawG_2 (k : Nat) (h1 : 320 ≤ k) (h2 : k < 480) : slawChunk k = true := by
  if h40 : k < 328 then exact slawC_40 k (by omega) h40 else
  if h41 : k < 336 then exact slawC_41 k (by omega) h41 else
  if h42 : k < 344 then exact slawC_42 k (by omega) h42 else
  if h43 : k < 352 then exact slawC_43 k (by omega) h43 else
  if h44 : k < 360 then exact slawC_44 k (by omega) h44 else
  if h45 : k < 368 then exact slawC_45 k (by omega) h45 else
  if h46 : k < 376 then exact slawC_46 k (by omega) h46 else
  if h47 : k < 384 then exact slawC_47 k (by omega) h47 else
  if h48 : k < 392 then exact slawC_48 k (by omega) h48 else
  if h49 : k < 400 then exact slawC_49 k (by omega) h49 else
  if h50 : k < 408 then exact slawC_50 k (by omega) h50 else
  if h51 : k < 416 then exact slawC_51 k (by omega) h51 else
  if h52 : k < 424 then exact slawC_52 k (by omega) h52 else
  if h53 : k < 432 then exact slawC_53 k (by omega) h53 else
  if h54 : k < 440 then exact slawC_54 k (by omega) h54 else
  if h55 : k < 448 then exact slawC_55 k (by omega) h55 else
  if h56 : k < 456 then exact slawC_56 k (by omega) h56 else
  if h57 : k < 464 then exact slawC_57 k (by omega) h57 else
  if h58 : k < 472 then exact slawC_58 k (by omega) h58 else
  if h59 : k < 480 then exact slawC_59 k (by omega) h59 else
  omega
theorem slawG_3 (k : Nat) (h1 : 480 ≤ k) (h2 : k < 640) : slawChunk k = true := by
  if h60 : k < 488 then exact slawC_60 k (by omega) h60 else
  if h61 : k < 496 then exact slawC_61 k (by omega) h61 else
  if h62 : k < 504 then exact slawC_62 k (by omega) h62 else
  if h63 : k < 512 then exact slawC_63 k (by omega) h63 else
  if h64 : k < 520 then exact slawC_64 k (by omega) h64 else
  if h65 : k < 528 then exact slawC_65 k (by omega) h65 else
  if h66 : k < 536 then exact slawC_66 k (by omega) h66 else
  if h67 : k < 544 then exact slawC_67 k (by omega) h67 else
  if h68 : k < 552 then exact slawC_68 k (by omega) h68 else
  if h69 : k < 560 then exact slawC_69 k (by omega) h69 else
  if h70 : k < 568 then exact slawC_70 k (by omega) h70 else
  if h71 : k < 576 then exact slawC_71 k (by omega) h71 else
  if h72 : k < 584 then exact slawC_72 k (by omega) h72 else
  if h73 : k < 592 then exact slawC_73 k (by omega) h73 else
  if h74 : k < 600 then exact slawC_74 k (by omega) h74 else
  if h75 : k < 608 then exact slawC_75 k (by omega) h75 else
  if h76 : k < 616 then exact slawC_76 k (by omega) h76 else
  if h77 : k < 624 then exact slawC_77 k (by omega) h77 else
  if h78 : k < 632 then exact slawC_78 k (by omega) h78 else
  if h79 : k < 640 then exact slawC_79 k (by omega) h79 else
  omega
theorem slawG_4 (k : Nat) (h1 : 640 ≤ k) (h2 : k < 800) : slawChunk k = true := by
  if h80 : k < 648 then exact slawC_80 k (by omega) h80 else
  if h81 : k < 656 then exact slawC_81 k (by omega) h81 else
  if h82 : k < 664 then exact slawC_82 k (by omega) h82 else
  if h83 : k < 672 then exact slawC_83 k (by omega) h83 else
  if h84 : k < 680 then exact slawC_84 k (by omega) h84 else
  if h85 : k < 688 then exact slawC_85 k (by omega) h85 else
  if h86 : k < 696 then exact slawC_86 k (by omega) h86 else
  if h87 : k < 704 then exact slawC_87 k (by omega) h87 else
  if h88 : k < 712 then exact slawC_88 k (by omega) h88 else
  if h89 : k < 720 then exact slawC_89 k (by omega) h89 else
  if h90 : k < 728 then exact slawC_90 k (by omega) h90 else
  if h91 : k < 736 then exact slawC_91 k (by omega) h91 else
  if h92 : k < 744 then exact slawC_92 k (by omega) h92 else
  if h93 : k < 752 then exact slawC_93 k (by omega) h93 else
  if h94 : k < 760 then exact slawC_94 k (by omega) h94 else
  if h95 : k < 768 then exact slawC_95 k (by omega) h95 else
  if h96 : k < 776 then exact slawC_96 k (by omega) h96 else
  if h97 : k < 784 then exact slawC_97 k (by omega) h97 else
  if h98 : k < 792 then exact slawC_98 k (by omega) h98 else
  if h99 : k < 800 then exact slawC_99 k (by omega) h99 else
  omega
theorem slawG_5 (k : Nat) (h1 : 800 ≤ k) (h2 : k < 904) : slawChunk k = true := by
  if h100 : k < 808 then exact slawC_100 k (by omega) h100 else
  if h101 : k < 816 then exact slawC_101 k (by omega) h101 else
  if h102 : k < 824 then exact slawC_102 k (by omega) h102 else
  if h103 : k < 832 then exact slawC_103 k (by omega) h103 else
  if h104 : k < 840 then exact slawC_104 k (by omega) h104 else
  if h105 : k < 848 then exact slawC_105 k (by omega) h105 else
  if h106 : k < 856 then exact slawC_106 k (by omega) h106 else
  if h107 : k < 864 then exact slawC_107 k (by omega) h107 else
  if h108 : k < 872 then exact slawC_108 k (by omega) h108 else
  if h109 : k < 880 then exact slawC_109 k (by omega) h109 else
  if h110 : k < 888 then exact slawC_110 k (by omega) h110 else
  if h111 : k < 896 then exact slawC_111 k (by omega) h111 else
  if h112 : k < 904 then exact slawC_112 k (by omega) h112 else
  omega
theorem slawChunk_all (k : Nat) (h : k < 904) : slawChunk k = true := by
  if h0 : k < 160 then exact slawG_0 k (by omega) h0 else
  if h1 : k < 320 then exact slawG_1 k (by omega) h1 else
  if h2 : k < 480 then exact slawG_2 k (by omega) h2 else
  if h3 : k < 640 then exact slawG_3 k (by omega) h3 else
  if h4 : k < 800 then exact slawG_4 k (by omega) h4 else
  if h5 : k < 904 then exact slawG_5 k (by omega) h5 else
  omega
end MD
